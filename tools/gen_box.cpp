#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

namespace fs = std::filesystem;
using U = unsigned __int128;

static std::string u128ToStr(U x) {
  if (x == 0) return "0";
  std::string s;
  while (x > 0) {
    s.push_back(char('0' + int(x % 10)));
    x /= 10;
  }
  std::reverse(s.begin(), s.end());
  return s;
}

static int pop(int x) { return __builtin_popcount((unsigned)x); }
static int runs(int x) { return pop(x & ~(x << 1)); }
static bool evenRuns(int x, int a) {
  int len = 0;
  for (int i = 0; i <= a; i++) {
    if (i < a && (x & (1 << i))) ++len;
    else { if (len % 2) return false; len = 0; }
  }
  return true;
}

static int packKey(int c, int s, int q, int k) {
  return (((c * 8 + s) * 4 + q) * 16 + k);
}

// Emit normalized Vec literal of depth d covering [lo, lo + 2^d)
static void emitVec(std::ostream& os, const std::vector<U>& v, int d, int lo) {
  int len = 1 << d;
  bool allZero = true;
  for (int i = lo; i < lo + len; i++) {
    if (v[i] != 0) { allZero = false; break; }
  }
  if (allZero) {
    os << ".z";
    return;
  }
  if (d == 0) {
    os << "(.leaf " << u128ToStr(v[lo]) << ")";
    return;
  }
  int half = len >> 1;
  os << "(.node ";
  emitVec(os, v, d - 1, lo);
  os << " ";
  emitVec(os, v, d - 1, lo + half);
  os << ")";
}

// Emit VecTable literal of depth d covering keys [base, base + 2^d)
static void emitVecTable(std::ostream& os, const std::map<int, const std::vector<U>*>& entries,
                         int a, int d, int base) {
  auto it = entries.lower_bound(base);
  int hi = base + (1 << d);
  if (it == entries.end() || it->first >= hi) {
    os << ".empty";
    return;
  }
  if (d == 0) {
    os << "(.leaf ";
    emitVec(os, *it->second, a, 0);
    os << ")";
    return;
  }
  int half = 1 << (d - 1);
  os << "(.node ";
  emitVecTable(os, entries, a, d - 1, base);
  os << " ";
  emitVecTable(os, entries, a, d - 1, base + half);
  os << ")";
}

struct TableShard {
  int id;
  int d;
  int base;
  uint64_t weight;
};

static void planTableShards(const std::map<int, uint64_t>& weights, int d, int base,
                            uint64_t maxWeight, std::vector<TableShard>& shards) {
  auto it = weights.lower_bound(base);
  int hi = base + (1 << d);
  if (it == weights.end() || it->first >= hi) return;
  uint64_t tot = 0;
  int count = 0;
  for (auto p = it; p != weights.end() && p->first < hi; ++p) {
    tot += p->second;
    count++;
  }
  if (tot <= maxWeight || d == 0 || count <= 1) {
    shards.push_back({(int)shards.size(), d, base, tot});
    return;
  }
  int half = 1 << (d - 1);
  planTableShards(weights, d - 1, base, maxWeight, shards);
  planTableShards(weights, d - 1, base + half, maxWeight, shards);
}

static void emitTableAssembly(std::ostream& os, const std::map<int, uint64_t>& weights,
                              const std::map<std::pair<int, int>, int>& shardMap,
                              const std::string& shardPrefix, int d, int base) {
  auto it = weights.lower_bound(base);
  int hi = base + (1 << d);
  if (it == weights.end() || it->first >= hi) {
    os << ".empty";
    return;
  }
  auto sit = shardMap.find({d, base});
  if (sit != shardMap.end()) {
    os << shardPrefix << sit->second << ".table";
    return;
  }
  int half = 1 << (d - 1);
  os << "(.node ";
  emitTableAssembly(os, weights, shardMap, shardPrefix, d - 1, base);
  os << " ";
  emitTableAssembly(os, weights, shardMap, shardPrefix, d - 1, base + half);
  os << ")";
}

static void emitTableSoundAssembly(std::ostream& os, const std::map<int, uint64_t>& weights,
                                   const std::map<std::pair<int, int>, int>& shardMap,
                                   const std::string& shardPrefix, int d, int base) {
  auto it = weights.lower_bound(base);
  int hi = base + (1 << d);
  if (it == weights.end() || it->first >= hi) {
    os << "(subtableSound_empty " << d << " " << base << ")";
    return;
  }
  auto sit = shardMap.find({d, base});
  if (sit != shardMap.end()) {
    os << shardPrefix << sit->second << ".sound";
    return;
  }
  int half = 1 << (d - 1);
  os << "(subtableSound_node (by decide) ";
  emitTableSoundAssembly(os, weights, shardMap, shardPrefix, d - 1, base);
  os << " ";
  emitTableSoundAssembly(os, weights, shardMap, shardPrefix, d - 1, base + half);
  os << ")";
}

enum class CertKind { Dead, Leaf, PruneAgg, Branch };

struct CertNode {
  CertKind kind;
  int r, used, spent, prev, seen;
  int pruneBandMask = 0;
  std::vector<U> vec; // Stored for non-empty Branch nodes
  struct Child {
    int col, pc, ns;
    std::unique_ptr<CertNode> node;
  };
  std::vector<Child> children;
  uint64_t subNodes = 1;

  bool isFlat() const {
    return kind != CertKind::Branch || children.empty();
  }
};

static void emitFlatCert(std::ostream& os, const CertNode& n) {
  assert(n.isFlat());
  switch (n.kind) {
    case CertKind::Dead: os << ".dead"; break;
    case CertKind::Leaf: os << ".leaf"; break;
    case CertKind::PruneAgg: os << ".pruneAgg"; break;
    case CertKind::Branch: os << "(.branch " << n.pruneBandMask << " [])"; break;
  }
}

struct Generator {
  int a, b, N, S, Q, numBands, K;
  bool trackEnds;
  std::string nsName;
  std::string boxMod;
  fs::path outDir;
  uint64_t wChunkSteps, aggChunkGe, sChunkNodes;

  std::vector<int> pc, cost, hit, bands;
  std::vector<std::vector<int>> columns;
  std::vector<std::vector<std::vector<int>>> outs;

  std::vector<std::vector<U>> W, Wagg;
  std::vector<U> e0, zero;

  size_t wIdx(int r, int c, int s, int q, int k) const {
    return ((((size_t(r) * 33 + c) * (S + 1) + s) * Q + q) * K + k);
  }

  Generator(int aa, int bb, const std::string& ns, const fs::path& dir,
            uint64_t wChunk, uint64_t aggChunk, uint64_t sChunk)
      : a(aa), b(bb), N(1 << a), S(17 - a - b),
        Q(b == 8 && a >= 5 ? 4 : 1),
        numBands(a <= 4 ? 2 : (a <= 6 ? 3 : 4)),
        K((1 << numBands) - 1),
        trackEnds(Q == 4),
        nsName(ns),
        boxMod("Box_" + std::to_string(aa) + "x" + std::to_string(bb)),
        outDir(dir),
        wChunkSteps(wChunk), aggChunkGe(aggChunk), sChunkNodes(sChunk),
        pc(N), cost(N), hit(N), bands(N), columns(K),
        outs(N, std::vector<std::vector<int>>(N)),
        e0(N, 0), zero(N, 0) {
    e0[0] = 1;
    for (int col = 0; col < N; col++) {
      pc[col] = pop(col);
      cost[col] = col ? runs(col) - 1 : 0;
      hit[col] = ((col & 1) ? 1 : 0) | ((col & (1 << (a - 1))) ? 2 : 0);
      if (col) {
        int k = 0;
        for (int i = 0; i < a; i++)
          if (col & (1 << i)) k |= 1 << ((i * numBands) / a);
        bands[col] = k;
        columns[k - 1].push_back(col);
      }
      for (int m = col;; m = (m - 1) & col) {
        int free = col ^ m;
        for (int out = free;; out = (out - 1) & free) {
          if (evenRuns(free ^ out, a)) outs[col][m].push_back(out);
          if (!out) break;
        }
        if (!m) break;
      }
    }
  }

  inline bool legal(int r, int c, int s, int col) const {
    return cost[col] <= s && pc[col] <= c && c - pc[col] >= r - 1 && c - pc[col] <= (r - 1) * a;
  }
  inline int nq(int q, int col) const { return Q == 1 ? 0 : (q & ~hit[col]); }

  std::vector<U> advance(int col, const std::vector<U>& v) const {
    std::vector<U> out(N, 0);
    for (int m = col;; m = (m - 1) & col) {
      if (v[m]) for (int o : outs[col][m]) out[o] += v[m];
      if (!m) break;
    }
    return out;
  }

  const std::vector<U>& getW(int r, int c, int s, int q, int k) const {
    if (r == 0) return (c == 0 && q == 0) ? e0 : zero;
    if (s < 0 || c < r || c > r * a) return zero;
    return W[wIdx(r, c, s, q, k)];
  }

  U dotVal(const std::vector<U>& v, const std::vector<U>& u) const {
    U z = 0;
    for (int m = 0; m < N; m++) z += v[m] * u[m];
    return z;
  }

  std::string checkerImport() const {
    return nsName == "PhaseDCompute" ? "PhaseDCompute.NumericRoot" : "PhaseDSwar.PlainChecker";
  }

  std::string leanPathFor(const std::string& subMod) const {
    return (outDir / "lean" / boxMod / (subMod + ".lean")).string();
  }

  // Emit a depth-1 flat-branch proof for `n` inside stream `os` (no vecFwdCol nesting > 1!)
  // Returns local node id `nid` defining `v_{nid}`, `hwf_{nid}`, `node_{nid}`.
  int emitFlatBranchNode(std::ostream& os, const CertNode& n, int& localId, int& flatSliceId) const {
    assert(!n.isFlat());
    struct Seg {
      bool isFlatSlice;
      int id; // flatSliceId if isFlatSlice, else child node id
      int col, pc, ns;
    };
    std::vector<Seg> segs;
    // First emit all non-empty branch children recursively
    std::vector<int> childNodeIds(n.children.size(), -1);
    for (size_t i = 0; i < n.children.size(); i++) {
      if (!n.children[i].node->isFlat()) {
        childNodeIds[i] = emitFlatBranchNode(os, *n.children[i].node, localId, flatSliceId);
      }
    }

    int nid = localId++;
    os << "private def v_" << nid << " : Vec := ";
    emitVec(os, n.vec, a, 0);
    os << "\n";
    os << "private theorem hwf_" << nid << " : v_" << nid << ".WF " << a
       << " := Vec.wfBool_sound (by decide)\n";

    // Now partition n.children into contiguous flat slices and non-empty branch children
    size_t i = 0;
    while (i < n.children.size()) {
      if (!n.children[i].node->isFlat()) {
        segs.push_back({false, childNodeIds[i], n.children[i].col, n.children[i].pc, n.children[i].ns});
        i++;
      } else {
        size_t start = i;
        while (i < n.children.size() && n.children[i].node->isFlat()) i++;
        int fsid = flatSliceId++;
        os << "private def fc_" << fsid << " : List (Nat × Nat × Nat) := [";
        for (size_t j = start; j < i; j++) {
          if (j > start) os << ", ";
          os << "(" << n.children[j].col << ", " << n.children[j].pc << ", " << n.children[j].ns << ")";
        }
        os << "]\n";
        os << "private def ft_" << fsid << " : List SearchCert := [";
        for (size_t j = start; j < i; j++) {
          if (j > start) os << ", ";
          emitFlatCert(os, *n.children[j].node);
        }
        os << "]\n";
        os << "private theorem fh_" << fsid << " : ∀ item ∈ fc_" << fsid
           << ", ValidChild " << a << " " << S << " " << n.r << " " << n.used << " "
           << n.spent << " " << n.prev << " " << n.seen << " v_" << nid << " item.1 :=\n";
        os << "  checkChildrenSlice_sound (a := " << a << ") (trackEnds := " << (trackEnds ? "true" : "false")
           << ") (nb := " << numBands << ") (S := " << S << ")\n";
        os << "    (bandCols := " << boxMod << ".bandCols)\n";
        os << "    (ws := " << boxMod << ".Layers.ws_" << (n.r - 1)
           << ") (aggs := " << boxMod << ".Layers.aggs_" << (n.r - 1) << ")\n";
        os << "    (used := " << n.used << ") (spent := " << n.spent
           << ") (prev := " << n.prev << ") (seen := " << n.seen << ")\n";
        os << "    (v := v_" << nid << ") (sliceCols := fc_" << fsid << ") (sliceCerts := ft_" << fsid << ")\n";
        os << "    (by decide) (by decide) (by decide) (by decide) " << boxMod << ".bandCols_eq\n";
        os << "    " << boxMod << ".Layers.sound_" << (n.r - 1) << " hwf_" << nid << "\n";
        os << "    (checkSliceInfo_sound (by decide)) (by decide)\n";
        segs.push_back({true, fsid, 0, 0, 0});
      }
    }

    os << "private theorem node_" << nid << " : ValidSearchState " << a << " " << S << " " << n.r << " "
       << n.used << " " << n.spent << " " << n.prev << " " << n.seen << " v_" << nid << " := by\n";
    os << "  apply validSearchState_of_branch (a := " << a << ") (nb := " << numBands
       << ") (S := " << S << ") (r := " << (n.r - 1) << ")\n";
    os << "    (used := " << n.used << ") (spent := " << n.spent
       << ") (prev := " << n.prev << ") (seen := " << n.seen
       << ") (pruneBandMask := " << n.pruneBandMask << ")\n";
    os << "    (trackEnds := " << (trackEnds ? "true" : "false") << ")\n";
    os << "    (curW := " << boxMod << ".W_" << n.r << ".table)\n";
    os << "    (bandCols := " << boxMod << ".bandCols)\n";
    os << "    (by decide) (by decide) (by decide) (by decide) " << boxMod << ".bandCols_eq\n";
    os << "    hwf_" << nid << " " << boxMod << ".W_" << n.r << ".sound (by decide)\n";

    os << "  have hpart : legalChildrenInBands " << a << " " << S << " " << n.r << " "
       << n.used << " " << n.spent << " " << n.prev << " " << n.seen << " "
       << n.pruneBandMask << " " << numBands << " " << boxMod << ".bandCols = ";
    for (size_t k = 0; k < segs.size(); k++) {
      if (segs[k].isFlatSlice) {
        os << "fc_" << segs[k].id;
        if (k + 1 < segs.size()) os << " ++ (";
      } else {
        os << "(" << segs[k].col << ", " << segs[k].pc << ", " << segs[k].ns << ") :: ";
        if (k + 1 < segs.size()) os << "(";
        else os << "[]";
      }
    }
    for (size_t k = 0; k + 1 < segs.size(); k++) os << ")";
    os << " := by decide\n";
    os << "  rw [hpart]\n";
    os << "  exact ";
    for (size_t k = 0; k < segs.size(); k++) {
      if (segs[k].isFlatSlice) {
        if (k + 1 < segs.size()) os << "(" << boxMod << ".forall_mem_append fh_" << segs[k].id << " ";
        else os << "fh_" << segs[k].id;
      } else {
        os << "(" << boxMod << ".forall_mem_cons (" << boxMod << ".validChild_of_step_eqEval hwf_" << nid
           << " hwf_" << segs[k].id << " (by decide) (by decide) (by decide) (by decide) node_" << segs[k].id << ") ";
        if (k + 1 == segs.size()) os << boxMod << ".forall_mem_nil";
      }
    }
    for (size_t k = 0; k < segs.size(); k++) {
      if (segs[k].isFlatSlice) {
        if (k + 1 < segs.size()) os << ")";
      } else {
        os << ")";
      }
    }
    os << "\n\n";
    return nid;
  }

  void run() {
    auto t0 = std::chrono::steady_clock::now();
    size_t totalW = size_t(b + 1) * 33 * (S + 1) * Q * K;
    W.resize(totalW);
    Wagg.resize(totalW);

    for (int r = 1; r <= b; r++) {
      for (int c = r; c <= std::min(32, r * a); c++) {
        for (int s = 0; s <= S; s++) {
          for (int q = 0; q < Q; q++) {
            for (int k = 0; k < K; k++) {
              std::vector<U> best(N, 0);
              for (int col : columns[k]) {
                if (!legal(r, c, s, col)) continue;
                int cc = c - pc[col], ss = s - cost[col], cq = nq(q, col);
                if (r == 1) {
                  if (cc == 0 && cq == 0) {
                    auto cand = advance(col, e0);
                    for (int m = 0; m < N; m++) best[m] = std::max(best[m], cand[m]);
                  }
                } else {
                  for (int nx = 0; nx < K; nx++) {
                    if (K > 1 && !((k + 1) & (nx + 1))) continue;
                    const auto& ch = getW(r - 1, cc, ss, cq, nx);
                    auto cand = advance(col, ch);
                    for (int m = 0; m < N; m++) best[m] = std::max(best[m], cand[m]);
                  }
                }
              }
              W[wIdx(r, c, s, q, k)] = std::move(best);
            }
            for (int bp = 0; bp < K; bp++) {
              std::vector<U> agg(N, 0);
              for (int nx = 0; nx < K; nx++) {
                if (K > 1 && !((bp + 1) & (nx + 1))) continue;
                const auto& wv = W[wIdx(r, c, s, q, nx)];
                for (int m = 0; m < N; m++) agg[m] = std::max(agg[m], wv[m]);
              }
              Wagg[wIdx(r, c, s, q, bp)] = std::move(agg);
            }
          }
        }
      }
    }

    std::unordered_set<size_t> rootW, rootAgg;
    uint64_t totalNodes = 0, eq2000 = 0;

    std::function<std::unique_ptr<CertNode>(int, int, int, int, int, const std::vector<U>&)> dfs =
        [&](int j, int used, int spent, int prev, int seenRows, const std::vector<U>& v) -> std::unique_ptr<CertNode> {
      totalNodes++;
      int r = b - j, c = 32 - used;
      auto node = std::make_unique<CertNode>();
      node->r = r; node->used = used; node->spent = spent; node->prev = prev; node->seen = seenRows;

      bool any = false;
      for (U x : v) if (x) { any = true; break; }
      if (!any) {
        node->kind = CertKind::Dead;
        node->subNodes = 1;
        return node;
      }
      if (r == 0) {
        if (v[0] == 2000) eq2000++;
        assert(v[0] != 2000 && "Found 2000 tiling!");
        assert(used == 32 && "Leaf with used != 32!");
        node->kind = CertKind::Leaf;
        node->subNodes = 1;
        return node;
      }
      int q = Q == 1 ? 0 : (3 & ~hit[seenRows]);
      int srem = S - spent;
      if (K > 1 && prev != 0 && dotVal(v, Wagg[wIdx(r, c, srem, q, bands[prev] - 1)]) < 2000) {
        rootAgg.insert(wIdx(r, c, srem, q, bands[prev] - 1));
        node->kind = CertKind::PruneAgg;
        node->subNodes = 1;
        return node;
      }
      int pruneMask = 0;
      std::vector<int> aliveBands;
      for (int k = 0; k < K; k++) {
        if (K > 1 && prev && !(bands[prev] & (k + 1))) continue;
        U d = dotVal(v, getW(r, c, srem, q, k));
        if (d < 2000) {
          pruneMask |= (1 << k);
          rootW.insert(wIdx(r, c, srem, q, k));
        } else {
          aliveBands.push_back(k);
        }
      }
      node->kind = CertKind::Branch;
      node->pruneBandMask = pruneMask;
      uint64_t sub = 1;
      for (int k : aliveBands) {
        for (int col : columns[k]) {
          if (pc[col] > c || c - pc[col] < r - 1 || c - pc[col] > (r - 1) * a) continue;
          if (prev && !(prev & col)) continue;
          int ns = spent + cost[col] + pop(col & ~prev & seenRows);
          if (ns > S) continue;
          int seen2 = seenRows | col;
          if (pop((N - 1) ^ seen2) > c - pc[col]) continue;
          auto ch = dfs(j + 1, used + pc[col], ns, col, seen2, advance(col, v));
          sub += ch->subNodes;
          node->children.push_back({col, pc[col], ns, std::move(ch)});
        }
      }
      if (!node->children.empty()) {
        node->vec = v;
      }
      node->subNodes = sub;
      return node;
    };

    auto rootCert = dfs(0, 0, 0, 0, 0, e0);
    assert(eq2000 == 0);

    // Closure of W and Agg tables
    std::unordered_set<size_t> closedW = rootW, closedAgg = rootAgg;
    std::vector<size_t> qW(rootW.begin(), rootW.end()), qAgg(rootAgg.begin(), rootAgg.end());
    size_t iW = 0, iAgg = 0;
    auto pushW = [&](size_t id) { if (closedW.insert(id).second) qW.push_back(id); };
    auto pushAgg = [&](size_t id) { if (closedAgg.insert(id).second) qAgg.push_back(id); };

    std::vector<std::map<int, const std::vector<U>*>> layerW(b + 1), layerAgg(b + 1);
    std::vector<std::map<int, uint64_t>> layerWWeight(b + 1), layerAggWeight(b + 1);
    uint64_t totalWSteps = 0, totalGe = 0;

    while (iW < qW.size() || iAgg < qAgg.size()) {
      while (iAgg < qAgg.size()) {
        size_t id = qAgg[iAgg++];
        size_t t = id;
        int bp = t % K; t /= K; int q = t % Q; t /= Q; int s = t % (S + 1); t /= (S + 1); int c = t % 33; int r = t / 33;
        int pk = packKey(c, s, q, bp);
        layerAgg[r][pk] = &Wagg[id];
        uint64_t wt = 0;
        for (int nx = 0; nx < K; nx++) {
          if (K > 1 && !((bp + 1) & (nx + 1))) continue;
          pushW(wIdx(r, c, s, q, nx));
          wt++;
          totalGe++;
        }
        layerAggWeight[r][pk] = std::max<uint64_t>(1, wt);
      }
      while (iW < qW.size()) {
        size_t id = qW[iW++];
        size_t t = id;
        int k = t % K; t /= K; int q = t % Q; t /= Q; int s = t % (S + 1); t /= (S + 1); int c = t % 33; int r = t / 33;
        int pk = packKey(c, s, q, k);
        layerW[r][pk] = &W[id];
        const auto& u = W[id];
        uint64_t wt = 0;
        for (int col : columns[k]) {
          if (!legal(r, c, s, col)) continue;
          int cc = c - pc[col], ss = s - cost[col], cq = nq(q, col);
          if (r == 1) {
            if (cc == 0 && cq == 0) { wt++; totalWSteps++; }
            continue;
          }
          if (K > 1) {
            const auto& chAgg = Wagg[wIdx(r - 1, cc, ss, cq, k)];
            auto cand = advance(col, chAgg);
            bool ok = true;
            for (int m = 0; m < N; m++) if (u[m] < cand[m]) { ok = false; break; }
            if (ok) {
              pushAgg(wIdx(r - 1, cc, ss, cq, k));
              wt++; totalWSteps++;
              continue;
            }
          }
          for (int nx = 0; nx < K; nx++) {
            if (K > 1 && !((k + 1) & (nx + 1))) continue;
            pushW(wIdx(r - 1, cc, ss, cq, nx));
            wt++; totalWSteps++;
          }
        }
        layerWWeight[r][pk] = std::max<uint64_t>(1, wt);
      }
    }

    fs::create_directories(outDir / "lean" / boxMod);
    fs::create_directories(outDir / "build" / "lib" / "lean" / boxMod);

    struct Stage {
      std::string name;
      std::vector<std::string> mods;
    };
    std::vector<Stage> stages;

    // Stage 0: BandCols.lean
    {
      std::ofstream os(leanPathFor("BandCols"));
      os << "import " << checkerImport() << "\n\n";
      os << "namespace " << boxMod << "\n";
      os << "open " << nsName << "\n\n";
      os << "def a : Nat := " << a << "\n";
      os << "def b : Nat := " << b << "\n";
      os << "def S : Nat := " << S << "\n";
      os << "def nb : Nat := " << numBands << "\n";
      os << "def trackEnds : Bool := " << (trackEnds ? "true" : "false") << "\n\n";
      os << "def bandCols : List (List (Nat × Nat × Nat)) := mkBandCols " << a << " " << numBands << "\n";
      os << "theorem bandCols_eq : bandCols = mkBandCols " << a << " " << numBands << " := rfl\n\n";
      os << "def vecEqEval (v1 v2 : Vec) : Bool :=\n";
      os << "  v1.geAll v2 && v2.geAll v1\n\n";
      os << "theorem vecEqEval_sound {d : Nat} {v1 v2 : Vec} (h1 : v1.WF d) (h2 : v2.WF d)\n";
      os << "    (h : vecEqEval v1 v2 = true) : ∀ m, v1.eval d m = v2.eval d m := by\n";
      os << "  simp only [vecEqEval, Bool.and_eq_true] at h\n";
      os << "  intro m\n";
      os << "  exact Nat.le_antisymm (Vec.geAll_sound h2 h1 h.2 m) (Vec.geAll_sound h1 h2 h.1 m)\n\n";
      os << "theorem validSearchState_of_eqEval {a S r used spent prev seen : Nat} {v1 v2 : Vec}\n";
      os << "    (h1 : v1.WF a) (h2 : v2.WF a)\n";
      os << "    (heq : vecEqEval v1 v2 = true)\n";
      os << "    (hvalid : ValidSearchState a S r used spent prev seen v2) :\n";
      os << "    ValidSearchState a S r used spent prev seen v1 := by\n";
      os << "  refine ⟨h1, fun rest hvr => ?_⟩\n";
      os << "  have hne := hvalid.2 rest hvr\n";
      os << "  have hdot : dotSum (2 ^ a) (v1.eval a) (suffixCount a rest) =\n";
      os << "      dotSum (2 ^ a) (v2.eval a) (suffixCount a rest) := by\n";
      os << "    unfold dotSum\n";
      os << "    exact sumFin_congr (fun m _ => by rw [vecEqEval_sound h1 h2 heq m])\n";
      os << "  rwa [hdot]\n\n";
      os << "theorem validChild_of_step_eqEval {a S r used spent prev seen col used' spent' seen' : Nat} {v v' : Vec}\n";
      os << "    (hwf : v.WF a) (hwf' : v'.WF a)\n";
      os << "    (h1 : used + popcount a col = used')\n";
      os << "    (h2 : spent + vCost a col + hExtra a prev seen col = spent')\n";
      os << "    (h3 : (seen ||| col) = seen')\n";
      os << "    (heq : vecEqEval (vecFwdCol a col v) v' = true)\n";
      os << "    (hstep : ValidSearchState a S r used' spent' col seen' v') :\n";
      os << "    ValidChild a S (r + 1) used spent prev seen v col := by\n";
      os << "  have hstep1 := validSearchState_of_eqEval (vecFwdCol_spec hwf).1 hwf' heq hstep\n";
      os << "  subst h1; subst h2; subst h3\n";
      os << "  exact validChild_of_validSearchState_step hwf hstep1\n\n";
      os << "theorem forall_mem_append {α : Type} {P : α → Prop} {l1 l2 : List α}\n";
      os << "    (h1 : ∀ x ∈ l1, P x) (h2 : ∀ x ∈ l2, P x) : ∀ x ∈ l1 ++ l2, P x := by\n";
      os << "  intro x hx\n";
      os << "  rcases List.mem_append.mp hx with h | h\n";
      os << "  · exact h1 x h\n";
      os << "  · exact h2 x h\n\n";
      os << "theorem forall_mem_cons {α : Type} {P : α → Prop} {x0 : α} {l : List α}\n";
      os << "    (h0 : P x0) (hl : ∀ x ∈ l, P x) : ∀ x ∈ x0 :: l, P x := by\n";
      os << "  intro x hx\n";
      os << "  rcases List.mem_cons.mp hx with rfl | h\n";
      os << "  · exact h0\n";
      os << "  · exact hl x h\n\n";
      os << "theorem forall_mem_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by\n";
      os << "  intro x hx; cases hx\n\n";
      os << "end " << boxMod << "\n";
      stages.push_back({"BandCols", {"BandCols"}});
    }

    // Layers r = 1 .. b: W_r then Agg_r
    int totalWShards = 0, totalAggShards = 0;
    for (int r = 1; r <= b; r++) {
      std::string wMod = "W_" + std::to_string(r);
      std::string aggMod = "Agg_" + std::to_string(r);
      std::string prevWMod = "W_" + std::to_string(r - 1);
      std::string prevAggMod = "Agg_" + std::to_string(r - 1);

      if (layerW[r].empty()) {
        std::ofstream os(leanPathFor(wMod));
        os << "import " << boxMod << ".BandCols\n\n";
        os << "namespace " << boxMod << "." << wMod << "\n";
        os << "open " << nsName << "\n\n";
        os << "def table : VecTable := .empty\n";
        os << "theorem sound : TableWSound " << a << " " << numBands << " " << r << " table :=\n";
        os << "  subtableSound_empty 15 0\n";
        os << "end " << boxMod << "." << wMod << "\n";
        stages.push_back({wMod, {wMod}});
      } else {
        uint64_t layerTotW = 0;
        for (const auto& kv : layerWWeight[r]) layerTotW += kv.second;
        uint64_t effWChunk = std::max<uint64_t>(wChunkSteps, (layerTotW + 47) / 48);
        std::vector<TableShard> shards;
        planTableShards(layerWWeight[r], 15, 0, effWChunk, shards);
        if (shards.size() <= 1) {
          std::ofstream os(leanPathFor(wMod));
          os << "import " << boxMod << ".BandCols\n";
          if (r >= 2) {
            os << "import " << boxMod << "." << prevWMod << "\n";
            os << "import " << boxMod << "." << prevAggMod << "\n";
          }
          os << "\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n";
          os << "namespace " << boxMod << "." << wMod << "\n";
          os << "open " << nsName << "\n\n";
          os << "def table : VecTable := ";
          emitVecTable(os, layerW[r], a, 15, 0);
          os << "\n\n";
          os << "theorem sound : TableWSound " << a << " " << numBands << " " << r << " table :=\n";
          os << "  checkSubtable_sound (fun _ _ h => checkWEntry_sound (a := " << a << ") (trackEnds := "
             << (trackEnds ? "true" : "false") << ") (nb := " << numBands << ") (r := " << r << ")\n";
          os << "    (bandCols := " << boxMod << ".bandCols)\n";
          if (r == 1) {
            os << "    (prevW := .empty) (prevAgg := .empty)\n";
            os << "    (by decide) (by decide) (by decide) " << boxMod << ".bandCols_eq\n";
            os << "    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) h)\n";
          } else {
            os << "    (prevW := " << boxMod << "." << prevWMod << ".table) (prevAgg := " << boxMod << "." << prevAggMod << ".table)\n";
            os << "    (by decide) (by decide) (by decide) " << boxMod << ".bandCols_eq\n";
            os << "    (fun _ => " << boxMod << "." << prevWMod << ".sound) (fun _ => " << boxMod << "." << prevAggMod << ".sound) h)\n";
          }
          os << "    (by decide) (by decide)\n";
          os << "end " << boxMod << "." << wMod << "\n";
          stages.push_back({wMod, {wMod}});
        } else {
          Stage st{wMod + "_shards", {}};
          std::map<std::pair<int, int>, int> shardMap;
          for (const auto& sh : shards) {
            shardMap[{sh.d, sh.base}] = sh.id;
            std::string sMod = wMod + "_s" + std::to_string(sh.id);
            st.mods.push_back(sMod);
            totalWShards++;
            std::ofstream os(leanPathFor(sMod));
            os << "import " << boxMod << ".BandCols\n";
            if (r >= 2) {
              os << "import " << boxMod << "." << prevWMod << "\n";
              os << "import " << boxMod << "." << prevAggMod << "\n";
            }
            os << "\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n";
            os << "namespace " << boxMod << "." << sMod << "\n";
            os << "open " << nsName << "\n\n";
            os << "def table : VecTable := ";
            emitVecTable(os, layerW[r], a, sh.d, sh.base);
            os << "\n\n";
            os << "theorem sound : SubtableSound (ValidWKey " << a << " " << numBands << " " << r << ") "
               << sh.d << " " << sh.base << " table :=\n";
            os << "  checkSubtable_sound (fun _ _ h => checkWEntry_sound (a := " << a << ") (trackEnds := "
               << (trackEnds ? "true" : "false") << ") (nb := " << numBands << ") (r := " << r << ")\n";
            os << "    (bandCols := " << boxMod << ".bandCols)\n";
            if (r == 1) {
              os << "    (prevW := .empty) (prevAgg := .empty)\n";
              os << "    (by decide) (by decide) (by decide) " << boxMod << ".bandCols_eq\n";
              os << "    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) h)\n";
            } else {
              os << "    (prevW := " << boxMod << "." << prevWMod << ".table) (prevAgg := " << boxMod << "." << prevAggMod << ".table)\n";
              os << "    (by decide) (by decide) (by decide) " << boxMod << ".bandCols_eq\n";
              os << "    (fun _ => " << boxMod << "." << prevWMod << ".sound) (fun _ => " << boxMod << "." << prevAggMod << ".sound) h)\n";
            }
            os << "    (by decide) (by decide)\n";
            os << "end " << boxMod << "." << sMod << "\n";
          }
          stages.push_back(std::move(st));

          std::ofstream os(leanPathFor(wMod));
          for (const auto& sh : shards) {
            os << "import " << boxMod << "." << wMod << "_s" << sh.id << "\n";
          }
          os << "\nnamespace " << boxMod << "." << wMod << "\n";
          os << "open " << nsName << "\n\n";
          os << "def table : VecTable := ";
          emitTableAssembly(os, layerWWeight[r], shardMap, boxMod + "." + wMod + "_s", 15, 0);
          os << "\n\n";
          os << "theorem sound : TableWSound " << a << " " << numBands << " " << r << " table :=\n  ";
          emitTableSoundAssembly(os, layerWWeight[r], shardMap, boxMod + "." + wMod + "_s", 15, 0);
          os << "\nend " << boxMod << "." << wMod << "\n";
          stages.push_back({wMod, {wMod}});
        }
      }

      if (layerAgg[r].empty()) {
        std::ofstream os(leanPathFor(aggMod));
        os << "import " << boxMod << ".BandCols\n\n";
        os << "namespace " << boxMod << "." << aggMod << "\n";
        os << "open " << nsName << "\n\n";
        os << "def table : VecTable := .empty\n";
        os << "theorem sound : TableAggSound " << a << " " << numBands << " " << r << " table :=\n";
        os << "  subtableSound_empty 15 0\n";
        os << "end " << boxMod << "." << aggMod << "\n";
        stages.push_back({aggMod, {aggMod}});
      } else {
        uint64_t layerTotA = 0;
        for (const auto& kv : layerAggWeight[r]) layerTotA += kv.second;
        uint64_t effAggChunk = std::max<uint64_t>(aggChunkGe, (layerTotA + 47) / 48);
        std::vector<TableShard> shards;
        planTableShards(layerAggWeight[r], 15, 0, effAggChunk, shards);
        if (shards.size() <= 1) {
          std::ofstream os(leanPathFor(aggMod));
          os << "import " << boxMod << "." << wMod << "\n\n";
          os << "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n";
          os << "namespace " << boxMod << "." << aggMod << "\n";
          os << "open " << nsName << "\n\n";
          os << "def table : VecTable := ";
          emitVecTable(os, layerAgg[r], a, 15, 0);
          os << "\n\n";
          os << "theorem sound : TableAggSound " << a << " " << numBands << " " << r << " table :=\n";
          os << "  checkSubtable_sound (fun _ _ h => checkAggEntry_sound (a := " << a << ") (nb := " << numBands << ") (r := " << r << ")\n";
          os << "    (curW := " << boxMod << "." << wMod << ".table) (by decide) " << boxMod << "." << wMod << ".sound h)\n";
          os << "    (by decide) (by decide)\n";
          os << "end " << boxMod << "." << aggMod << "\n";
          stages.push_back({aggMod, {aggMod}});
        } else {
          Stage st{aggMod + "_shards", {}};
          std::map<std::pair<int, int>, int> shardMap;
          for (const auto& sh : shards) {
            shardMap[{sh.d, sh.base}] = sh.id;
            std::string sMod = aggMod + "_s" + std::to_string(sh.id);
            st.mods.push_back(sMod);
            totalAggShards++;
            std::ofstream os(leanPathFor(sMod));
            os << "import " << boxMod << "." << wMod << "\n\n";
            os << "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n";
            os << "namespace " << boxMod << "." << sMod << "\n";
            os << "open " << nsName << "\n\n";
            os << "def table : VecTable := ";
            emitVecTable(os, layerAgg[r], a, sh.d, sh.base);
            os << "\n\n";
            os << "theorem sound : SubtableSound (ValidAggKey " << a << " " << numBands << " " << r << ") "
               << sh.d << " " << sh.base << " table :=\n";
            os << "  checkSubtable_sound (fun _ _ h => checkAggEntry_sound (a := " << a << ") (nb := " << numBands << ") (r := " << r << ")\n";
            os << "    (curW := " << boxMod << "." << wMod << ".table) (by decide) " << boxMod << "." << wMod << ".sound h)\n";
            os << "    (by decide) (by decide)\n";
            os << "end " << boxMod << "." << sMod << "\n";
          }
          stages.push_back(std::move(st));

          std::ofstream os(leanPathFor(aggMod));
          for (const auto& sh : shards) {
            os << "import " << boxMod << "." << aggMod << "_s" << sh.id << "\n";
          }
          os << "\nnamespace " << boxMod << "." << aggMod << "\n";
          os << "open " << nsName << "\n\n";
          os << "def table : VecTable := ";
          emitTableAssembly(os, layerAggWeight[r], shardMap, boxMod + "." + aggMod + "_s", 15, 0);
          os << "\n\n";
          os << "theorem sound : TableAggSound " << a << " " << numBands << " " << r << " table :=\n  ";
          emitTableSoundAssembly(os, layerAggWeight[r], shardMap, boxMod + "." + aggMod + "_s", 15, 0);
          os << "\nend " << boxMod << "." << aggMod << "\n";
          stages.push_back({aggMod, {aggMod}});
        }
      }
    }

    // Layers.lean
    {
      std::ofstream os(leanPathFor("Layers"));
      os << "import " << boxMod << ".BandCols\n";
      for (int r = 1; r <= b; r++) {
        os << "import " << boxMod << ".W_" << r << "\n";
        os << "import " << boxMod << ".Agg_" << r << "\n";
      }
      os << "\nnamespace " << boxMod << ".Layers\n";
      os << "open " << nsName << "\n\n";
      os << "def ws_0 : List VecTable := []\n";
      os << "def aggs_0 : List VecTable := []\n";
      os << "theorem sound_0 : LayersSound " << a << " " << numBands << " ws_0 aggs_0 := trivial\n\n";
      for (int r = 1; r <= b; r++) {
        os << "def ws_" << r << " : List VecTable := " << boxMod << ".W_" << r << ".table :: ws_" << (r - 1) << "\n";
        os << "def aggs_" << r << " : List VecTable := " << boxMod << ".Agg_" << r << ".table :: aggs_" << (r - 1) << "\n";
        os << "theorem sound_" << r << " : LayersSound " << a << " " << numBands << " ws_" << r << " aggs_" << r << " :=\n";
        os << "  ⟨" << boxMod << ".W_" << r << ".sound, " << boxMod << ".Agg_" << r << ".sound, sound_" << (r - 1) << "⟩\n\n";
      }
      os << "end " << boxMod << ".Layers\n";
      stages.push_back({"Layers", {"Layers"}});
    }

    // Search tree sharding (EVERY branch uses concrete Vec + depth-1 flat proofs!)
    sChunkNodes = std::max<uint64_t>(sChunkNodes, (totalNodes + 399) / 400);
    Stage sliceStage{"Search_shards", {}};
    int nextSliceId = 0;
    int nextSplitNodeId = 0;

    // Emit a shard file S_{sid}.lean covering children [startIdx, endIdx) of parent `parent`
    // Exports: `v`, `sliceCols`, `sound : ∀ item ∈ sliceCols, ValidChild ... v item.1`
    auto emitShardFile = [&](const CertNode& parent, size_t startIdx, size_t endIdx) -> int {
      int sid = nextSliceId++;
      std::string sMod = "S_" + std::to_string(sid);
      sliceStage.mods.push_back(sMod);
      std::ofstream os(leanPathFor(sMod));
      os << "import " << boxMod << ".Layers\n\n";
      os << "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n";
      os << "namespace " << boxMod << "." << sMod << "\n";
      os << "open " << nsName << "\n\n";

      int localId = 0, flatSliceId = 0;
      std::vector<int> childNodeIds(endIdx - startIdx, -1);
      for (size_t i = startIdx; i < endIdx; i++) {
        if (!parent.children[i].node->isFlat()) {
          childNodeIds[i - startIdx] = emitFlatBranchNode(os, *parent.children[i].node, localId, flatSliceId);
        }
      }

      os << "def pv : Vec := ";
      emitVec(os, parent.vec, a, 0);
      os << "\n";
      os << "private theorem hpwf : pv.WF " << a << " := Vec.wfBool_sound (by decide)\n";

      struct Seg {
        bool isFlatSlice;
        int id;
        int col, pc, ns;
      };
      std::vector<Seg> segs;
      size_t i = startIdx;
      while (i < endIdx) {
        if (!parent.children[i].node->isFlat()) {
          segs.push_back({false, childNodeIds[i - startIdx],
                          parent.children[i].col, parent.children[i].pc, parent.children[i].ns});
          i++;
        } else {
          size_t st = i;
          while (i < endIdx && parent.children[i].node->isFlat()) i++;
          int fsid = flatSliceId++;
          os << "private def fc_" << fsid << " : List (Nat × Nat × Nat) := [";
          for (size_t j = st; j < i; j++) {
            if (j > st) os << ", ";
            os << "(" << parent.children[j].col << ", " << parent.children[j].pc << ", " << parent.children[j].ns << ")";
          }
          os << "]\n";
          os << "private def ft_" << fsid << " : List SearchCert := [";
          for (size_t j = st; j < i; j++) {
            if (j > st) os << ", ";
            emitFlatCert(os, *parent.children[j].node);
          }
          os << "]\n";
          os << "private theorem fh_" << fsid << " : ∀ item ∈ fc_" << fsid
             << ", ValidChild " << a << " " << S << " " << parent.r << " " << parent.used << " "
             << parent.spent << " " << parent.prev << " " << parent.seen << " pv item.1 :=\n";
          os << "  checkChildrenSlice_sound (a := " << a << ") (trackEnds := " << (trackEnds ? "true" : "false")
             << ") (nb := " << numBands << ") (S := " << S << ")\n";
          os << "    (bandCols := " << boxMod << ".bandCols)\n";
          os << "    (ws := " << boxMod << ".Layers.ws_" << (parent.r - 1)
             << ") (aggs := " << boxMod << ".Layers.aggs_" << (parent.r - 1) << ")\n";
          os << "    (used := " << parent.used << ") (spent := " << parent.spent
             << ") (prev := " << parent.prev << ") (seen := " << parent.seen << ")\n";
          os << "    (v := pv) (sliceCols := fc_" << fsid << ") (sliceCerts := ft_" << fsid << ")\n";
          os << "    (by decide) (by decide) (by decide) (by decide) " << boxMod << ".bandCols_eq\n";
          os << "    " << boxMod << ".Layers.sound_" << (parent.r - 1) << " hpwf\n";
          os << "    (checkSliceInfo_sound (by decide)) (by decide)\n";
          segs.push_back({true, fsid, 0, 0, 0});
        }
      }

      os << "def sliceCols : List (Nat × Nat × Nat) := [";
      for (size_t j = startIdx; j < endIdx; j++) {
        if (j > startIdx) os << ", ";
        os << "(" << parent.children[j].col << ", " << parent.children[j].pc << ", " << parent.children[j].ns << ")";
      }
      os << "]\n\n";

      os << "theorem sound : ∀ item ∈ sliceCols,\n";
      os << "    ValidChild " << a << " " << S << " " << parent.r << " " << parent.used << " "
         << parent.spent << " " << parent.prev << " " << parent.seen << " pv item.1 := by\n";
      os << "  have hpart : sliceCols = ";
      for (size_t k = 0; k < segs.size(); k++) {
        if (segs[k].isFlatSlice) {
          os << "fc_" << segs[k].id;
          if (k + 1 < segs.size()) os << " ++ (";
        } else {
          os << "(" << segs[k].col << ", " << segs[k].pc << ", " << segs[k].ns << ") :: ";
          if (k + 1 < segs.size()) os << "(";
          else os << "[]";
        }
      }
      for (size_t k = 0; k + 1 < segs.size(); k++) os << ")";
      os << " := rfl\n";
      os << "  rw [hpart]\n";
      os << "  exact ";
      for (size_t k = 0; k < segs.size(); k++) {
        if (segs[k].isFlatSlice) {
          if (k + 1 < segs.size()) os << "(" << boxMod << ".forall_mem_append fh_" << segs[k].id << " ";
          else os << "fh_" << segs[k].id;
        } else {
          os << "(" << boxMod << ".forall_mem_cons (" << boxMod << ".validChild_of_step_eqEval hpwf"
             << " hwf_" << segs[k].id << " (by decide) (by decide) (by decide) (by decide) node_" << segs[k].id << ") ";
          if (k + 1 == segs.size()) os << boxMod << ".forall_mem_nil";
        }
      }
      for (size_t k = 0; k < segs.size(); k++) {
        if (segs[k].isFlatSlice) {
          if (k + 1 < segs.size()) os << ")";
        } else {
          os << ")";
        }
      }
      os << "\n\nend " << boxMod << "." << sMod << "\n";
      return sid;
    };

    std::ostringstream searchBody;

    struct TopSeg {
      bool isShard;
      int id; // shardId if isShard, else splitNodeId
      int col, pc, ns;
    };

    std::function<int(const CertNode&)> emitSplitNode = [&](const CertNode& n) -> int {
      assert(!n.isFlat());
      std::vector<TopSeg> segs;
      size_t i = 0;
      while (i < n.children.size()) {
        if (n.children[i].node->subNodes > sChunkNodes) {
          int childNodeId = emitSplitNode(*n.children[i].node);
          segs.push_back({false, childNodeId, n.children[i].col, n.children[i].pc, n.children[i].ns});
          i++;
        } else {
          size_t start = i;
          uint64_t acc = 0;
          while (i < n.children.size() && n.children[i].node->subNodes <= sChunkNodes) {
            if (i > start && acc + n.children[i].node->subNodes > sChunkNodes) break;
            acc += n.children[i].node->subNodes;
            i++;
          }
          int sid = emitShardFile(n, start, i);
          segs.push_back({true, sid, 0, 0, 0});
        }
      }

      int nid = nextSplitNodeId++;
      searchBody << "private def v_" << nid << " : Vec := ";
      emitVec(searchBody, n.vec, a, 0);
      searchBody << "\n";
      searchBody << "private theorem hwf_" << nid << " : v_" << nid << ".WF " << a
                 << " := Vec.wfBool_sound (by decide)\n";
      searchBody << "private theorem node_" << nid << " : ValidSearchState " << a << " " << S << " " << n.r << " "
                 << n.used << " " << n.spent << " " << n.prev << " " << n.seen << " v_" << nid << " := by\n";
      searchBody << "  apply validSearchState_of_branch (a := " << a << ") (nb := " << numBands
                 << ") (S := " << S << ") (r := " << (n.r - 1) << ")\n";
      searchBody << "    (used := " << n.used << ") (spent := " << n.spent
                 << ") (prev := " << n.prev << ") (seen := " << n.seen
                 << ") (pruneBandMask := " << n.pruneBandMask << ")\n";
      searchBody << "    (trackEnds := " << (trackEnds ? "true" : "false") << ")\n";
      searchBody << "    (curW := " << boxMod << ".W_" << n.r << ".table)\n";
      searchBody << "    (bandCols := " << boxMod << ".bandCols)\n";
      searchBody << "    (by decide) (by decide) (by decide) (by decide) " << boxMod << ".bandCols_eq\n";
      searchBody << "    hwf_" << nid << " " << boxMod << ".W_" << n.r << ".sound (by decide)\n";

      searchBody << "  have hpart : legalChildrenInBands " << a << " " << S << " " << n.r << " "
                 << n.used << " " << n.spent << " " << n.prev << " " << n.seen << " "
                 << n.pruneBandMask << " " << numBands << " " << boxMod << ".bandCols = ";
      for (size_t k = 0; k < segs.size(); k++) {
        if (segs[k].isShard) {
          searchBody << boxMod << ".S_" << segs[k].id << ".sliceCols";
          if (k + 1 < segs.size()) searchBody << " ++ (";
        } else {
          searchBody << "(" << segs[k].col << ", " << segs[k].pc << ", " << segs[k].ns << ") :: ";
          if (k + 1 < segs.size()) searchBody << "(";
          else searchBody << "[]";
        }
      }
      for (size_t k = 0; k + 1 < segs.size(); k++) searchBody << ")";
      searchBody << " := by decide\n";
      searchBody << "  rw [hpart]\n";
      searchBody << "  exact ";
      for (size_t k = 0; k < segs.size(); k++) {
        if (segs[k].isShard) {
          if (k + 1 < segs.size()) {
            searchBody << "(" << boxMod << ".forall_mem_append " << boxMod << ".S_" << segs[k].id << ".sound ";
          } else {
            searchBody << boxMod << ".S_" << segs[k].id << ".sound";
          }
        } else {
          searchBody << "(" << boxMod << ".forall_mem_cons (" << boxMod << ".validChild_of_step_eqEval hwf_" << nid
                     << " hwf_" << segs[k].id << " (by decide) (by decide) (by decide) (by decide) node_" << segs[k].id << ") ";
          if (k + 1 == segs.size()) searchBody << boxMod << ".forall_mem_nil";
        }
      }
      for (size_t k = 0; k < segs.size(); k++) {
        if (segs[k].isShard) {
          if (k + 1 < segs.size()) searchBody << ")";
        } else {
          searchBody << ")";
        }
      }
      searchBody << "\n\n";
      return nid;
    };

    bool rootWasSplit = (!rootCert->isFlat() && rootCert->subNodes > sChunkNodes);
    int rootNodeId = -1;
    if (rootWasSplit) {
      rootNodeId = emitSplitNode(*rootCert);
      if (!sliceStage.mods.empty()) {
        stages.push_back(sliceStage);
      }
    }

    // Write Search.lean
    {
      std::ofstream os(leanPathFor("Search"));
      os << "import " << boxMod << ".Layers\n";
      for (const auto& sm : sliceStage.mods) {
        os << "import " << boxMod << "." << sm << "\n";
      }
      os << "\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n";
      os << "namespace " << boxMod << "\n";
      os << "open " << nsName << "\n\n";
      if (rootWasSplit) {
        os << searchBody.str();
        os << "theorem validRoot : ValidSearchState " << a << " " << S << " " << b
           << " 0 0 0 0 (Vec.e0 " << a << ") :=\n";
        os << "  validSearchState_of_eqEval (Vec.e0_spec " << a << ").1 hwf_" << rootNodeId
           << " (by decide) node_" << rootNodeId << "\n\n";
      } else if (!rootCert->isFlat()) {
        int localId = 0, flatSliceId = 0;
        int rnid = emitFlatBranchNode(os, *rootCert, localId, flatSliceId);
        os << "theorem validRoot : ValidSearchState " << a << " " << S << " " << b
           << " 0 0 0 0 (Vec.e0 " << a << ") :=\n";
        os << "  validSearchState_of_eqEval (Vec.e0_spec " << a << ").1 hwf_" << rnid
           << " (by decide) node_" << rnid << "\n\n";
      } else {
        os << "def rootCert : SearchCert := ";
        emitFlatCert(os, *rootCert);
        os << "\n\n";
        os << "theorem validRoot : ValidSearchState " << a << " " << S << " " << b
           << " 0 0 0 0 (Vec.e0 " << a << ") :=\n";
        os << "  checkSearchCert_sound_aux (a := " << a << ") (trackEnds := " << (trackEnds ? "true" : "false")
           << ") (nb := " << numBands << ") (S := " << S << ")\n";
        os << "    (bandCols := " << boxMod << ".bandCols)\n";
        os << "    (by decide) (by decide) (by decide) (by decide) " << boxMod << ".bandCols_eq\n";
        os << "    " << boxMod << ".Layers.ws_" << b << " " << boxMod << ".Layers.aggs_" << b << "\n";
        os << "    " << boxMod << ".Layers.sound_" << b << "\n";
        os << "    0 0 0 0 (Vec.e0 " << a << ") rootCert (Vec.e0_spec " << a << ").1 (Or.inl rfl) (by decide)\n\n";
      }

      if (nsName == "PhaseDCompute") {
        os << "theorem box_ne_2000 {cols : List Nat}\n";
        os << "    (hrest : ValidRest " << a << " " << S << " " << b << " 0 0 0 0 cols) :\n";
        os << "    numericCount " << a << " cols ≠ 2000 :=\n";
        os << "  numericCount_ne_2000_of_validRoot validRoot hrest\n";
      } else {
        os << "theorem box_ne_2000 :\n";
        os << "    ∀ cells : List Domino32.Cell,\n";
        os << "      cells.Pairwise (fun x y => Domino32.cellLt x y = true) →\n";
        os << "      Domino32.BoardConnected cells →\n";
        os << "      cells.length = 32 →\n";
        os << "      Domino32.InTrueBox (" << a << " : Int) (" << b << " : Int) cells →\n";
        os << "      Domino32.TilingCount cells ≠ 2000 :=\n";
        os << "  box_ne_2000_of_validRoot (by decide) validRoot\n";
      }
      os << "\nend " << boxMod << "\n";
      stages.push_back({"Search", {"Search"}});
    }

    // Write manifest.json
    {
      std::ofstream os((outDir / "manifest.json").string());
      os << "{\n";
      os << "  \"box\": \"" << a << "x" << b << "\",\n";
      os << "  \"boxMod\": \"" << boxMod << "\",\n";
      os << "  \"namespace\": \"" << nsName << "\",\n";
      os << "  \"a\": " << a << ", \"b\": " << b << ", \"S\": " << S
         << ", \"nb\": " << numBands << ", \"trackEnds\": " << (trackEnds ? "true" : "false") << ",\n";
      os << "  \"stats\": {\n";
      os << "    \"search_nodes\": " << totalNodes << ",\n";
      os << "    \"w_vecs\": " << closedW.size() << ",\n";
      os << "    \"agg_vecs\": " << closedAgg.size() << ",\n";
      os << "    \"w_steps\": " << totalWSteps << ",\n";
      os << "    \"ge_checks\": " << totalGe << ",\n";
      os << "    \"w_shards\": " << totalWShards << ",\n";
      os << "    \"agg_shards\": " << totalAggShards << ",\n";
      os << "    \"search_shards\": " << sliceStage.mods.size() << ",\n";
      os << "    \"split_nodes\": " << nextSplitNodeId << "\n";
      os << "  },\n";
      os << "  \"stages\": [\n";
      for (size_t i = 0; i < stages.size(); i++) {
        os << "    {\"name\": \"" << stages[i].name << "\", \"mods\": [";
        for (size_t j = 0; j < stages[i].mods.size(); j++) {
          if (j) os << ", ";
          os << "\"" << stages[i].mods[j] << "\"";
        }
        os << "]}" << (i + 1 < stages.size() ? "," : "") << "\n";
      }
      os << "  ]\n";
      os << "}\n";
    }

    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    std::cout << "GEN_OK " << boxMod << " (" << nsName << "):"
              << " nodes=" << totalNodes
              << " W=" << closedW.size() << " (steps=" << totalWSteps << ", shards=" << totalWShards << ")"
              << " Agg=" << closedAgg.size() << " (ge=" << totalGe << ", shards=" << totalAggShards << ")"
              << " S_shards=" << sliceStage.mods.size() << " split_nodes=" << nextSplitNodeId
              << " gen_ms=" << ms << "\n";
  }
};

int main(int argc, char** argv) {
  if (argc < 4) {
    std::cerr << "Usage: gen_box <a> <b> <out_dir> [--ns PhaseDCompute|PhaseDSwar] [--w-chunk N] [--agg-chunk N] [--s-chunk N]\n";
    return 1;
  }
  int a = std::atoi(argv[1]);
  int b = std::atoi(argv[2]);
  fs::path outDir = argv[3];
  std::string ns = "PhaseDCompute";
  uint64_t wChunk = (a <= 4) ? 200 : (a == 5 ? 150 : (a == 6 ? 120 : (a == 7 ? 80 : 40)));
  uint64_t aggChunk = (a <= 5) ? 40 : (a == 6 ? 30 : (a == 7 ? 20 : 12));
  uint64_t sChunk = (a <= 4) ? 300 : (a == 5 ? 250 : (a == 6 ? 200 : (a == 7 ? 150 : 80)));

  for (int i = 4; i < argc; i++) {
    std::string arg = argv[i];
    if (arg == "--ns" && i + 1 < argc) ns = argv[++i];
    else if (arg == "--w-chunk" && i + 1 < argc) wChunk = std::stoull(argv[++i]);
    else if (arg == "--agg-chunk" && i + 1 < argc) aggChunk = std::stoull(argv[++i]);
    else if (arg == "--s-chunk" && i + 1 < argc) sChunk = std::stoull(argv[++i]);
  }
  Generator g(a, b, ns, outDir, wChunk, aggChunk, sChunk);
  g.run();
  return 0;
}
