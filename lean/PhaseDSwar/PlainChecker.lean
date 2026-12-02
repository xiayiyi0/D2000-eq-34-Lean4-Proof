import PhaseDSwar.Geometry

namespace PhaseDSwar

open Domino32

/-! # Computable `Vec.WF` check -/

def Vec.wfBool : Vec → Nat → Bool
  | .z, _ => true
  | .leaf _, 0 => true
  | .node l r, d + 1 => l.wfBool d && r.wfBool d
  | _, _ => false

theorem Vec.wfBool_sound : ∀ {d : Nat} {v : Vec}, v.wfBool d = true → v.WF d
  | _, .z, _ => trivial
  | 0, .leaf _, _ => trivial
  | d + 1, .node l r, h => by
    simp only [Vec.wfBool, Bool.and_eq_true] at h
    exact ⟨Vec.wfBool_sound h.1, Vec.wfBool_sound h.2⟩
  | 0, .node _ _, h => by simp [Vec.wfBool] at h
  | _ + 1, .leaf _, h => by simp [Vec.wfBool] at h

/-! # Bit-packed keys and depth-15 `VecTable` binary trie -/

/-- Pack `(c, s, q, k)` with `c ≤ 32 < 64`, `s < 8`, `q < 4`, `k < 16` into 15 bits. -/
def packKey (c s q k : Nat) : Nat :=
  (((c * 8 + s) * 4 + q) * 16 + k)

def keyC (key : Nat) : Nat := key / 512
def keyS (key : Nat) : Nat := (key / 64) % 8
def keyQ (key : Nat) : Nat := (key / 16) % 4
def keyK (key : Nat) : Nat := key % 16

theorem packKey_lt {c s q k : Nat} (hc : c ≤ 32) (hs : s < 8) (hq : q < 4) (hk : k < 16) :
    packKey c s q k < 2 ^ 15 := by
  unfold packKey; omega

theorem keyC_packKey {c s q k : Nat} (hs : s < 8) (hq : q < 4) (hk : k < 16) :
    keyC (packKey c s q k) = c := by
  unfold keyC packKey; omega

theorem keyS_packKey {c s q k : Nat} (hs : s < 8) (hq : q < 4) (hk : k < 16) :
    keyS (packKey c s q k) = s := by
  unfold keyS packKey; omega

theorem lt_of_blt_eq_true {x y : Nat} (h : Nat.blt x y = true) : x < y :=
  Nat.le_of_ble_eq_true h

theorem keyQ_packKey {c s q k : Nat} (hq : q < 4) (hk : k < 16) :
    keyQ (packKey c s q k) = q := by
  unfold keyQ packKey; omega

theorem keyK_packKey {c s q k : Nat} (hk : k < 16) :
    keyK (packKey c s q k) = k := by
  unfold keyK packKey; omega

inductive VecTable where
  | empty
  | leaf (v : Vec)
  | node (l r : VecTable)

def VecTable.get : Nat → VecTable → Nat → Option Vec
  | 0, .leaf v, _ => some v
  | d + 1, .node l r, key => if bit key d then r.get d key else l.get d key
  | _, _, _ => none

def SubtableSound (P : Nat → Vec → Prop) (d base : Nat) (t : VecTable) : Prop :=
  ∀ key u, base ≤ key → key < base + 2 ^ d → t.get d key = some u → P key u

theorem subtableSound_empty {P : Nat → Vec → Prop} (d base : Nat) :
    SubtableSound P d base .empty := by
  intro key u _ _ h
  cases d <;> simp [VecTable.get] at h

theorem subtableSound_leaf {P : Nat → Vec → Prop} {base : Nat} {u : Vec}
    (hu : P base u) : SubtableSound P 0 base (.leaf u) := by
  intro key u' h1 h2 hget
  have hk : key = base := by simp at h2; omega
  subst hk
  simp only [VecTable.get, Option.some.injEq] at hget
  subst hget
  exact hu

private theorem bit_of_aligned_range {d base key : Nat}
    (halign : base % 2 ^ (d + 1) = 0) (hlo : base ≤ key) (hhi : key < base + 2 ^ (d + 1)) :
    (bit key d = false → key < base + 2 ^ d) ∧
    (bit key d = true → base + 2 ^ d ≤ key) := by
  have hp : 0 < 2 ^ d := pow2_pos d
  have hp1 : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [Nat.pow_succ]
  obtain ⟨q, hq⟩ : ∃ q, base = 2 ^ (d + 1) * q := ⟨base / 2 ^ (d + 1), by
    have := Nat.div_add_mod base (2 ^ (d + 1)); omega⟩
  have hdiv_base : base / 2 ^ d = 2 * q := by
    rw [hq, hp1, Nat.mul_assoc, Nat.mul_div_right _ hp]
  have hrem_lt : key - base < 2 ^ d * 2 := by rw [← hp1]; omega
  have hkey_eq : key = base + (key - base) := by omega
  have hdiv_key : key / 2 ^ d = 2 * q + (key - base) / 2 ^ d := by
    have h1 : key = 2 ^ d * (2 * q) + (key - base) := by
      have h2 : 2 ^ d * (2 * q) = base := by
        rw [hq, hp1, Nat.mul_assoc]
      omega
    exact Eq.trans (congrArg (· / 2 ^ d) h1) (Nat.mul_add_div hp (2 * q) (key - base))
  have hq_rem : (key - base) / 2 ^ d < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]; exact hrem_lt
  constructor
  · intro hbf
    rw [bit_eq_false_iff, hdiv_key, Nat.mul_add_mod, Nat.mod_eq_of_lt hq_rem] at hbf
    have hlt : key - base < 2 ^ d := by
      have hdm := Nat.div_add_mod (key - base) (2 ^ d)
      rw [hbf, Nat.mul_zero, Nat.zero_add] at hdm
      have hmod := Nat.mod_lt (key - base) hp
      omega
    omega
  · intro hbt
    rw [bit_eq_true_iff, hdiv_key, Nat.mul_add_mod, Nat.mod_eq_of_lt hq_rem] at hbt
    have hge : 2 ^ d ≤ key - base := by
      have hdm := Nat.div_add_mod (key - base) (2 ^ d)
      rw [hbt, Nat.mul_one] at hdm
      omega
    omega

theorem subtableSound_node {P : Nat → Vec → Prop} {d base : Nat} {l r : VecTable}
    (halign : base % 2 ^ (d + 1) = 0)
    (hl : SubtableSound P d base l)
    (hr : SubtableSound P d (base + 2 ^ d) r) :
    SubtableSound P (d + 1) base (.node l r) := by
  intro key u hlo hhi hget
  simp only [VecTable.get] at hget
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
  have ⟨hfl, htr⟩ := bit_of_aligned_range halign hlo hhi
  cases hb : bit key d
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hget
    exact hl key u hlo (hfl hb) hget
  · simp only [hb, ↓reduceIte] at hget
    exact hr key u (htr hb) (by omega) hget

def checkSubtable (chk : Nat → Vec → Bool) : Nat → Nat → VecTable → Bool
  | _, _, .empty => true
  | 0, base, .leaf v => chk base v
  | d + 1, base, .node l r =>
    checkSubtable chk d base l && checkSubtable chk d (base + 2 ^ d) r
  | _, _, _ => false

theorem checkSubtable_sound {P : Nat → Vec → Prop} {chk : Nat → Vec → Bool}
    (hchk : ∀ key v, chk key v = true → P key v) :
    ∀ {d base : Nat} {t : VecTable},
      base % 2 ^ d = 0 → checkSubtable chk d base t = true → SubtableSound P d base t
  | d, base, .empty, _, _ => subtableSound_empty d base
  | 0, base, .leaf v, _, h => subtableSound_leaf (hchk base v h)
  | d + 1, base, .node l r, halign, h => by
    simp only [checkSubtable, Bool.and_eq_true] at h
    have hp : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [Nat.pow_succ]
    have halign_l : base % 2 ^ d = 0 := by
      rw [hp] at halign
      have hdiv := Nat.div_add_mod base (2 ^ d * 2)
      have hbase : base = 2 ^ d * (2 * (base / (2 ^ d * 2))) := by
        rw [← Nat.mul_assoc]; omega
      rw [hbase, Nat.mul_mod_right]
    have halign_r : (base + 2 ^ d) % 2 ^ d = 0 := by
      rw [Nat.add_mod, halign_l, Nat.mod_self]; simp
    exact subtableSound_node halign
      (checkSubtable_sound hchk halign_l h.1)
      (checkSubtable_sound hchk halign_r h.2)
  | 0, _, .node _ _, _, h => by simp [checkSubtable] at h
  | _ + 1, _, .leaf _, _, h => by simp [checkSubtable] at h

/-! # Precomputed band-grouped column info `(col, popcount, vCost)` -/

def mkColInfo (a col : Nat) : Nat × Nat × Nat :=
  (col, popcount a col, vCost a col)

def mkBandCols (a nb : Nat) : List (List (Nat × Nat × Nat)) :=
  (List.range (2 ^ nb - 1)).map (fun k =>
    (((List.range (2 ^ a - 1)).map (· + 1)).filter (fun col => bandMask a nb col == k + 1)).map
      (mkColInfo a))

theorem mem_mkBandCols {a nb col : Nat} (ha : 0 < a) (hnb : 0 < nb)
    (hpos : 0 < col) (hlt : col < 2 ^ a) :
    let k := bandMask a nb col - 1
    k < 2 ^ nb - 1 ∧
    (col, popcount a col, vCost a col) ∈ (mkBandCols a nb).getD k [] := by
  have hbm_pos : 0 < bandMask a nb col := bandMask_pos hpos hlt
  have hbm_lt : bandMask a nb col < 2 ^ nb := bandMask_lt ha hnb
  have hk_lt : bandMask a nb col - 1 < 2 ^ nb - 1 := by omega
  refine ⟨hk_lt, ?_⟩
  unfold mkBandCols
  have hlen : ((List.range (2 ^ nb - 1)).map (fun k =>
      (((List.range (2 ^ a - 1)).map (· + 1)).filter (fun c => bandMask a nb c == k + 1)).map
        (mkColInfo a))).length = 2 ^ nb - 1 := by
    rw [List.length_map, List.length_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hk_lt)]
  simp only [Option.getD_some, List.getElem_map, List.getElem_range]
  apply List.mem_map.mpr
  refine ⟨col, ?_, rfl⟩
  apply List.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · apply List.mem_map.mpr
    refine ⟨col - 1, List.mem_range.mpr (by omega), by omega⟩
  · have : bandMask a nb col = bandMask a nb col - 1 + 1 := by omega
    rw [this]; exact beq_self_eq_true _

/-! # Exact `ValidW` and `ValidAgg` predicates and layer checkers -/

def qSatisfied (a q : Nat) (cols : List Nat) : Prop :=
  (bit q 0 = true → ∃ col ∈ cols, bit col 0 = true) ∧
  (bit q 1 = true → ∃ col ∈ cols, bit col (a - 1) = true)

theorem qSatisfied_zero (a : Nat) (cols : List Nat) : qSatisfied a 0 cols := by
  exact ⟨fun h => by simp [bit_zero] at h, fun h => by simp [bit_zero] at h⟩

theorem nextQ_lt (trackEnds : Bool) (a q col : Nat) : nextQ trackEnds a q col < 4 := by
  unfold nextQ
  cases trackEnds <;> simp
  split <;> split <;> omega

theorem reqQ_lt (trackEnds : Bool) (a seen : Nat) : reqQ trackEnds a seen < 4 := by
  unfold reqQ
  cases trackEnds <;> simp
  split <;> split <;> omega

theorem qSatisfied_nextQ {trackEnds : Bool} {a q col : Nat} {rest : List Nat}
    (hq : qSatisfied a q (col :: rest)) :
    qSatisfied a (nextQ trackEnds a q col) rest := by
  cases trackEnds with
  | false =>
    simp only [nextQ, Bool.not_false, ↓reduceIte]
    exact qSatisfied_zero a rest
  | true =>
    simp only [nextQ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hb0
      have hcond0 : (bit q 0 && !bit col 0) = true := by
        cases h0 : (bit q 0 && !bit col 0) with
        | true => rfl
        | false =>
          rw [h0] at hb0
          cases h1 : (bit q 1 && !bit col (a - 1)) <;> rw [h1] at hb0 <;> simp [bit] at hb0
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond0
      obtain ⟨c, hc, hbc⟩ := hq.1 hcond0.1
      rcases List.mem_cons.mp hc with rfl | hcr
      · rw [hcond0.2] at hbc; exact absurd hbc (by decide)
      · exact ⟨c, hcr, hbc⟩
    · intro hb1
      have hcond1 : (bit q 1 && !bit col (a - 1)) = true := by
        cases h1 : (bit q 1 && !bit col (a - 1)) with
        | true => rfl
        | false =>
          rw [h1] at hb1
          cases h0 : (bit q 0 && !bit col 0) <;> rw [h0] at hb1 <;> simp [bit] at hb1
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond1
      obtain ⟨c, hc, hbc⟩ := hq.2 hcond1.1
      rcases List.mem_cons.mp hc with rfl | hcr
      · rw [hcond1.2] at hbc; exact absurd hbc (by decide)
      · exact ⟨c, hcr, hbc⟩

theorem nextQ_eq_zero_of_singleton {trackEnds : Bool} {a q col : Nat}
    (hq : qSatisfied a q [col]) :
    nextQ trackEnds a q col = 0 := by
  cases trackEnds with
  | false => rfl
  | true =>
    simp only [nextQ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h0 : (bit q 0 && !bit col 0) = false := by
      cases hq0 : bit q 0
      · rfl
      · obtain ⟨c, hc, hbc⟩ := hq.1 hq0
        have : c = col := by simpa using hc
        subst this; simp [hbc]
    have h1 : (bit q 1 && !bit col (a - 1)) = false := by
      cases hq1 : bit q 1
      · rfl
      · obtain ⟨c, hc, hbc⟩ := hq.2 hq1
        have : c = col := by simpa using hc
        subst this; simp [hbc]
    simp [h0, h1]

theorem qSatisfied_reqQ {trackEnds : Bool} {a seen : Nat} {rest : List Nat}
    (ha : 0 < a)
    (hrows : ∀ i < a, bit seen i = true ∨ ∃ col ∈ rest, bit col i = true) :
    qSatisfied a (reqQ trackEnds a seen) rest := by
  cases trackEnds with
  | false =>
    simp only [reqQ, Bool.not_false, ↓reduceIte]
    exact qSatisfied_zero a rest
  | true =>
    simp only [reqQ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hb0
      have hs0 : bit seen 0 = false := by
        cases h0 : bit seen 0 with
        | false => rfl
        | true =>
          rw [h0] at hb0
          cases h1 : bit seen (a - 1) <;> rw [h1] at hb0 <;> simp [bit] at hb0
      rcases hrows 0 ha with h | h
      · rw [hs0] at h; exact absurd h (by decide)
      · exact h
    · intro hb1
      have hs1 : bit seen (a - 1) = false := by
        cases h1 : bit seen (a - 1) with
        | false => rfl
        | true =>
          rw [h1] at hb1
          cases h0 : bit seen 0 <;> rw [h0] at hb1 <;> simp [bit] at hb1
      rcases hrows (a - 1) (by omega) with h | h
      · rw [hs1] at h; exact absurd h (by decide)
      · exact h

theorem sumPopcount_bounds {a : Nat} : ∀ {cols : List Nat},
    (∀ col ∈ cols, 0 < col ∧ col < 2 ^ a) →
    cols.length ≤ sumPopcount a cols ∧ sumPopcount a cols ≤ cols.length * a
  | [], _ => by simp [sumPopcount]
  | col :: rest, hall => by
    have ⟨hpos, hlt⟩ := hall col (by simp)
    obtain ⟨i, hi, hbi⟩ := exists_bit_true_of_pos hpos hlt
    have hpc_pos : 0 < popcount a col := popcount_pos_of_bit hi hbi
    have hpc_le : popcount a col ≤ a := popcount_le a col
    have ⟨ih1, ih2⟩ := sumPopcount_bounds (cols := rest) (fun c hc => hall c (by simp [hc]))
    simp only [sumPopcount, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

def ValidSuffix (a nb r c s q k : Nat) (cols : List Nat) : Prop :=
  cols.length = r ∧
  (∀ col ∈ cols, 0 < col ∧ col < 2 ^ a) ∧
  sumPopcount a cols = c ∧
  sumVCost a cols ≤ s ∧
  qSatisfied a q cols ∧
  AdjColsIntersect cols ∧
  ∃ col rest, cols = col :: rest ∧ bandMask a nb col = k + 1

def ValidW (a nb r c s q k : Nat) (u : Vec) : Prop :=
  u.WF a ∧ ∀ cols, ValidSuffix a nb r c s q k cols →
    ∀ m < 2 ^ a, suffixCount a cols m ≤ u.eval a m

def ValidAgg (a nb r c s q bp : Nat) (u : Vec) : Prop :=
  u.WF a ∧ ∀ nx < 2 ^ nb - 1, 0 < ((bp + 1) &&& (nx + 1)) →
    ∀ cols, ValidSuffix a nb r c s q nx cols →
      ∀ m < 2 ^ a, suffixCount a cols m ≤ u.eval a m

def ValidWKey (a nb r : Nat) (key : Nat) (u : Vec) : Prop :=
  ValidW a nb r (keyC key) (keyS key) (keyQ key) (keyK key) u

def ValidAggKey (a nb r : Nat) (key : Nat) (u : Vec) : Prop :=
  ValidAgg a nb r (keyC key) (keyS key) (keyQ key) (keyK key) u

def TableWSound (a nb r : Nat) (t : VecTable) : Prop :=
  SubtableSound (ValidWKey a nb r) 15 0 t

def TableAggSound (a nb r : Nat) (t : VecTable) : Prop :=
  SubtableSound (ValidAggKey a nb r) 15 0 t

theorem tableWSound_get {a nb r c s q k : Nat} {t : VecTable} {u : Vec}
    (ht : TableWSound a nb r t)
    (hc : c ≤ 32) (hs : s < 8) (hq : q < 4) (hk : k < 16)
    (hget : t.get 15 (packKey c s q k) = some u) :
    ValidW a nb r c s q k u := by
  have hv := ht (packKey c s q k) u (Nat.zero_le _) (by simpa using packKey_lt hc hs hq hk) hget
  unfold ValidWKey at hv
  rw [keyC_packKey hs hq hk, keyS_packKey hs hq hk, keyQ_packKey hq hk, keyK_packKey hk] at hv
  exact hv

theorem tableAggSound_get {a nb r c s q bp : Nat} {t : VecTable} {u : Vec}
    (ht : TableAggSound a nb r t)
    (hc : c ≤ 32) (hs : s < 8) (hq : q < 4) (hbp : bp < 16)
    (hget : t.get 15 (packKey c s q bp) = some u) :
    ValidAgg a nb r c s q bp u := by
  have hv := ht (packKey c s q bp) u (Nat.zero_le _) (by simpa using packKey_lt hc hs hq hbp) hget
  unfold ValidAggKey at hv
  rw [keyC_packKey hs hq hbp, keyS_packKey hs hq hbp, keyQ_packKey hq hbp, keyK_packKey hbp] at hv
  exact hv

/-! ## Computable layer-`r` checkers for `W` and `Agg` -/

def checkWEntry (a : Nat) (trackEnds : Bool) (nb r : Nat)
    (bandCols : List (List (Nat × Nat × Nat)))
    (prevW prevAgg : VecTable) (key : Nat) (u : Vec) : Bool :=
  let c := keyC key
  let s := keyS key
  let q := keyQ key
  let k := keyK key
  let K := 2 ^ nb - 1
  u.wfBool a && Nat.ble 1 r && Nat.ble c 32 && Nat.blt k K &&
  (bandCols.getD k []).all (fun item =>
    let col := item.1
    let pc := item.2.1
    let vc := item.2.2
    if Nat.ble vc s && Nat.ble pc c then
      let cc := c - pc
      let ss := s - vc
      let cq := nextQ trackEnds a q col
      if Nat.ble (r - 1) cc && Nat.ble cc ((r - 1) * a) then
        if Nat.beq r 1 then
          if Nat.beq cc 0 && Nat.beq cq 0 then
            u.geAll (vecBwdCol a col (Vec.e0 a))
          else true
        else
          let aggOk :=
            match prevAgg.get 15 (packKey cc ss cq k) with
            | some uAgg => u.geAll (vecBwdCol a col uAgg)
            | none => false
          if aggOk then true
          else
            (List.range K).all (fun nx =>
              if Nat.beq ((k + 1) &&& (nx + 1)) 0 then true
              else
                match prevW.get 15 (packKey cc ss cq nx) with
                | some uNx => u.geAll (vecBwdCol a col uNx)
                | none => false)
      else true
    else true)

theorem checkWEntry_sound {a : Nat} {trackEnds : Bool} {nb r : Nat}
    {bandCols : List (List (Nat × Nat × Nat))}
    {prevW prevAgg : VecTable}
    (ha : 0 < a) (hnb1 : 0 < nb) (hnb4 : nb ≤ 4)
    (hbc : bandCols = mkBandCols a nb)
    (hpW : r ≥ 2 → TableWSound a nb (r - 1) prevW)
    (hpAgg : r ≥ 2 → TableAggSound a nb (r - 1) prevAgg)
    {key : Nat} {u : Vec}
    (hchk : checkWEntry a trackEnds nb r bandCols prevW prevAgg key u = true) :
    ValidWKey a nb r key u := by
  unfold checkWEntry at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hu_wf_b, hr_b⟩, hc_b⟩, hk_b⟩, hall_b⟩
  have hu_wf : u.WF a := Vec.wfBool_sound hu_wf_b
  have hr1 : 1 ≤ r := Nat.le_of_ble_eq_true hr_b
  have hc32 : keyC key ≤ 32 := Nat.le_of_ble_eq_true hc_b
  have hk_lt : keyK key < 2 ^ nb - 1 := lt_of_blt_eq_true hk_b
  have hs8 : keyS key < 8 := Nat.mod_lt _ (by decide)
  have hK16 : 2 ^ nb - 1 ≤ 16 := by
    have : 2 ^ nb ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hnb4
    omega
  refine ⟨hu_wf, fun cols hvs m hm => ?_⟩
  rcases hvs with ⟨hlen, hbounds, hpop, hvc, hqsat, hadj, col, rest, rfl, hbm⟩
  have ⟨hcol_pos, hcol_lt⟩ := hbounds col (by simp)
  have ⟨_, hmem_bc⟩ := mem_mkBandCols ha hnb1 hcol_pos hcol_lt
  have hk_eq : bandMask a nb col - 1 = keyK key := by omega
  rw [hk_eq, ← hbc] at hmem_bc
  have hitem := List.all_eq_true.mp hall_b (col, popcount a col, vCost a col) hmem_bc
  dsimp only at hitem
  simp only [sumPopcount, sumVCost, List.length_cons] at hlen hpop hvc
  have hvc_le : vCost a col ≤ keyS key := by omega
  have hpc_le : popcount a col ≤ keyC key := by omega
  rw [if_pos ⟨Nat.ble_eq.mpr hvc_le, Nat.ble_eq.mpr hpc_le⟩] at hitem
  have hrest_bounds : ∀ x ∈ rest, 0 < x ∧ x < 2 ^ a := fun x hx => hbounds x (by simp [hx])
  have ⟨hr_lo, hr_hi⟩ := sumPopcount_bounds hrest_bounds
  have hcc_eq : keyC key - popcount a col = sumPopcount a rest := by omega
  have hrest_len : rest.length = r - 1 := by omega
  rw [hrest_len] at hr_lo hr_hi
  rw [if_pos ⟨Nat.ble_eq.mpr (by omega), Nat.ble_eq.mpr (by omega)⟩] at hitem
  by_cases hr_eq : r = 1
  · have hbeq1 : Nat.beq r 1 = true := by simp [hr_eq]
    rw [if_pos hbeq1] at hitem
    have hrest_nil : rest = [] := by
      cases rest with | nil => rfl | cons _ _ => simp at hrest_len; omega
    subst hrest_nil
    have hcc0 : keyC key - popcount a col = 0 := by simp [hcc_eq, sumPopcount]
    have hcq0 : nextQ trackEnds a (keyQ key) col = 0 := nextQ_eq_zero_of_singleton hqsat
    rw [if_pos ⟨by simp [hcc0], by simp [hcq0]⟩] at hitem
    have ⟨he0_wf, he0_ev⟩ := Vec.e0_spec a
    have ⟨hbwd_wf, hbwd_ev⟩ := vecBwdCol_spec (col := col) he0_wf
    have hge := Vec.geAll_sound hu_wf hbwd_wf hitem m
    rw [hbwd_ev m hm] at hge
    rw [← bwdCol_suffixCount (a := a) (col := col) [] hm]
    have hsuf_eq : ∀ m' < 2 ^ a, suffixCount a [] m' = (Vec.e0 a).eval a m' := fun m' hm' => by
      rw [he0_ev m' hm']; rfl
    have hmono := bwdCol_mono (a := a) (col := col) (f := suffixCount a [])
      (g := (Vec.e0 a).eval a) (fun m' hm' => Nat.le_of_eq (hsuf_eq m' hm')) m hm
    exact Nat.le_trans hmono hge
  · have hr2 : r ≥ 2 := by omega
    have hbeq1 : Nat.beq r 1 = false := by
      cases h : Nat.beq r 1 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) hr_eq
    rw [if_neg (by simp [hbeq1])] at hitem
    cases rest with
    | nil => simp at hrest_len; omega
    | cons col2 tail =>
      have hadj1 : 0 < (col &&& col2) := hadj.1
      have hadj_rest : AdjColsIntersect (col2 :: tail) := hadj.2
      have ⟨hcol2_pos, hcol2_lt⟩ := hbounds col2 (by simp)
      have hbm2_pos : 0 < bandMask a nb col2 := bandMask_pos hcol2_pos hcol2_lt
      have hbm2_lt : bandMask a nb col2 < 2 ^ nb := bandMask_lt ha hnb1
      let nx := bandMask a nb col2 - 1
      have hnx_lt : nx < 2 ^ nb - 1 := by omega
      have hnx_16 : nx < 16 := by omega
      have hband_inter : 0 < ((keyK key + 1) &&& (nx + 1)) := by
        have hlt_and : (col &&& col2) < 2 ^ a := Nat.lt_of_le_of_lt Nat.and_le_left hcol_lt
        obtain ⟨i, hi, hbi⟩ := exists_bit_true_of_pos hadj1 hlt_and
        rw [bit_land, Bool.and_eq_true] at hbi
        have hbi_bm := bandMask_land_pos_of_common_bit (nb := nb) hi hbi.1 hbi.2
        have hbm2_eq : nx + 1 = bandMask a nb col2 := by omega
        rw [← hbm, hbm2_eq]; exact hbi_bm
      have hvs_rest : ValidSuffix a nb (r - 1) (keyC key - popcount a col)
          (keyS key - vCost a col) (nextQ trackEnds a (keyQ key) col) nx (col2 :: tail) :=
        ⟨hrest_len, hrest_bounds, hcc_eq.symm, by omega, qSatisfied_nextQ hqsat, hadj_rest,
          col2, tail, rfl, by omega⟩
      have hcc32 : keyC key - popcount a col ≤ 32 := by omega
      have hss8 : keyS key - vCost a col < 8 := by omega
      have hcq4 : nextQ trackEnds a (keyQ key) col < 4 := nextQ_lt trackEnds a (keyQ key) col
      have hk16 : keyK key < 16 := by omega
      -- Split on whether the `prevAgg` fast-path succeeded
      cases hagg_opt : prevAgg.get 15 (packKey (keyC key - popcount a col)
          (keyS key - vCost a col) (nextQ trackEnds a (keyQ key) col) (keyK key)) with
      | some uAgg =>
        rw [hagg_opt] at hitem
        dsimp only at hitem
        by_cases hagg_ge : u.geAll (vecBwdCol a col uAgg) = true
        · have hvAgg := tableAggSound_get (hpAgg hr2) hcc32 hss8 hcq4 hk16 hagg_opt
          have ⟨hbwd_wf, hbwd_ev⟩ := vecBwdCol_spec (col := col) hvAgg.1
          have hge := Vec.geAll_sound hu_wf hbwd_wf hagg_ge m
          rw [hbwd_ev m hm] at hge
          rw [← bwdCol_suffixCount (a := a) (col := col) (col2 :: tail) hm]
          have hmono := bwdCol_mono (a := a) (col := col)
            (hvAgg.2 nx hnx_lt hband_inter (col2 :: tail) hvs_rest) m hm
          exact Nat.le_trans hmono hge
        · rw [if_neg hagg_ge] at hitem
          have hnx_chk := List.all_eq_true.mp hitem nx (List.mem_range.mpr hnx_lt)
          have hne0 : Nat.beq ((keyK key + 1) &&& (nx + 1)) 0 = false := by
            cases h : Nat.beq ((keyK key + 1) &&& (nx + 1)) 0 with
            | false => rfl
            | true => have := Nat.eq_of_beq_eq_true h; omega
          rw [if_neg (by simp [hne0])] at hnx_chk
          cases hw_opt : prevW.get 15 (packKey (keyC key - popcount a col)
              (keyS key - vCost a col) (nextQ trackEnds a (keyQ key) col) nx) with
          | none => rw [hw_opt] at hnx_chk; simp at hnx_chk
          | some uNx =>
            rw [hw_opt] at hnx_chk
            have hvW := tableWSound_get (hpW hr2) hcc32 hss8 hcq4 hnx_16 hw_opt
            have ⟨hbwd_wf, hbwd_ev⟩ := vecBwdCol_spec (col := col) hvW.1
            have hge := Vec.geAll_sound hu_wf hbwd_wf hnx_chk m
            rw [hbwd_ev m hm] at hge
            rw [← bwdCol_suffixCount (a := a) (col := col) (col2 :: tail) hm]
            have hmono := bwdCol_mono (a := a) (col := col)
              (hvW.2 (col2 :: tail) hvs_rest) m hm
            exact Nat.le_trans hmono hge
      | none =>
        rw [hagg_opt] at hitem
        dsimp only at hitem
        rw [if_neg (by decide)] at hitem
        have hnx_chk := List.all_eq_true.mp hitem nx (List.mem_range.mpr hnx_lt)
        have hne0 : Nat.beq ((keyK key + 1) &&& (nx + 1)) 0 = false := by
          cases h : Nat.beq ((keyK key + 1) &&& (nx + 1)) 0 with
          | false => rfl
          | true => have := Nat.eq_of_beq_eq_true h; omega
        rw [if_neg (by simp [hne0])] at hnx_chk
        cases hw_opt : prevW.get 15 (packKey (keyC key - popcount a col)
            (keyS key - vCost a col) (nextQ trackEnds a (keyQ key) col) nx) with
        | none => rw [hw_opt] at hnx_chk; simp at hnx_chk
        | some uNx =>
          rw [hw_opt] at hnx_chk
          have hvW := tableWSound_get (hpW hr2) hcc32 hss8 hcq4 hnx_16 hw_opt
          have ⟨hbwd_wf, hbwd_ev⟩ := vecBwdCol_spec (col := col) hvW.1
          have hge := Vec.geAll_sound hu_wf hbwd_wf hnx_chk m
          rw [hbwd_ev m hm] at hge
          rw [← bwdCol_suffixCount (a := a) (col := col) (col2 :: tail) hm]
          have hmono := bwdCol_mono (a := a) (col := col)
            (hvW.2 (col2 :: tail) hvs_rest) m hm
          exact Nat.le_trans hmono hge

def checkAggEntry (a nb : Nat) (curW : VecTable) (key : Nat) (u : Vec) : Bool :=
  let c := keyC key
  let s := keyS key
  let q := keyQ key
  let bp := keyK key
  let K := 2 ^ nb - 1
  u.wfBool a && Nat.ble c 32 && Nat.blt bp K &&
  (List.range K).all (fun nx =>
    if Nat.beq ((bp + 1) &&& (nx + 1)) 0 then true
    else
      match curW.get 15 (packKey c s q nx) with
      | some uNx => u.geAll uNx
      | none => false)

theorem checkAggEntry_sound {a nb r : Nat} {curW : VecTable}
    (hnb4 : nb ≤ 4) (hcurW : TableWSound a nb r curW)
    {key : Nat} {u : Vec}
    (hchk : checkAggEntry a nb curW key u = true) :
    ValidAggKey a nb r key u := by
  unfold checkAggEntry at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hu_wf_b, hc_b⟩, hbp_b⟩, hall_b⟩
  have hu_wf : u.WF a := Vec.wfBool_sound hu_wf_b
  have hc32 : keyC key ≤ 32 := Nat.le_of_ble_eq_true hc_b
  have hs8 : keyS key < 8 := Nat.mod_lt _ (by decide)
  have hq4 : keyQ key < 4 := Nat.mod_lt _ (by decide)
  have hK16 : 2 ^ nb - 1 ≤ 16 := by
    have : 2 ^ nb ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hnb4
    omega
  refine ⟨hu_wf, fun nx hnx_lt hband cols hvs m hm => ?_⟩
  have hnx_chk := List.all_eq_true.mp hall_b nx (List.mem_range.mpr hnx_lt)
  have hne0 : Nat.beq ((keyK key + 1) &&& (nx + 1)) 0 = false := by
    cases h : Nat.beq ((keyK key + 1) &&& (nx + 1)) 0 with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true h; omega
  rw [if_neg (by simp [hne0])] at hnx_chk
  cases hw_opt : curW.get 15 (packKey (keyC key) (keyS key) (keyQ key) nx) with
  | none => rw [hw_opt] at hnx_chk; simp at hnx_chk
  | some uNx =>
    rw [hw_opt] at hnx_chk
    have hvW := tableWSound_get hcurW hc32 hs8 hq4 (by omega) hw_opt
    have hge := Vec.geAll_sound hu_wf hvW.1 hnx_chk m
    exact Nat.le_trans (hvW.2 cols hvs m hm) hge

/-! # Search state validity, `SearchCert`, and arbitrary-depth parallel splitting -/

def ValidRest (a S r used spent prev seen : Nat) (rest : List Nat) : Prop :=
  rest.length = r ∧
  (∀ col ∈ rest, 0 < col ∧ col < 2 ^ a) ∧
  used + sumPopcount a rest = 32 ∧
  spent + spentCols a prev seen rest ≤ S ∧
  (∀ i < a, bit seen i = true ∨ ∃ col ∈ rest, bit col i = true) ∧
  (prev = 0 ∨ ∀ col tl, rest = col :: tl → 0 < (prev &&& col)) ∧
  AdjColsIntersect rest

def ValidSearchState (a S r used spent prev seen : Nat) (v : Vec) : Prop :=
  v.WF a ∧ ∀ rest, ValidRest a S r used spent prev seen rest →
    dotSum (2 ^ a) (v.eval a) (suffixCount a rest) ≠ 2000

def ValidChild (a S r used spent prev seen : Nat) (v : Vec) (col : Nat) : Prop :=
  ∀ tl, ValidRest a S r used spent prev seen (col :: tl) →
    dotSum (2 ^ a) (v.eval a) (suffixCount a (col :: tl)) ≠ 2000

theorem missingRows_le_sumPopcount_of_cover {a : Nat} : ∀ {seen : Nat} {rest : List Nat},
    (∀ i < a, bit seen i = true ∨ ∃ col ∈ rest, bit col i = true) →
    missingRows a seen ≤ sumPopcount a rest
  | seen, [], hcover => by
    have hall : ∀ i < a, bit seen i = true := by
      intro i hi
      rcases hcover i hi with h | ⟨_, hm, _⟩
      · exact h
      · simp at hm
    rw [missingRows_zero_of_all_true hall]
    exact Nat.zero_le 0
  | seen, col :: tl, hcover => by
    have h1 := missingRows_le_add_popcount a seen col
    have hcover' : ∀ i < a, bit (seen ||| col) i = true ∨ ∃ c ∈ tl, bit c i = true := by
      intro i hi
      rcases hcover i hi with h | ⟨c, hc, hbc⟩
      · left; rw [bit_lor, h, Bool.true_or]
      · rcases List.mem_cons.mp hc with rfl | hctl
        · left; rw [bit_lor, hbc, Bool.or_true]
        · right; exact ⟨c, hctl, hbc⟩
    have ih := missingRows_le_sumPopcount_of_cover hcover'
    simp only [sumPopcount]
    omega

theorem validChild_of_validSearchState_step {a S r used spent prev seen col : Nat} {v : Vec}
    (hwf : v.WF a)
    (hstep : ValidSearchState a S r (used + popcount a col)
      (spent + vCost a col + hExtra a prev seen col) col (seen ||| col) (vecFwdCol a col v)) :
    ValidChild a S (r + 1) used spent prev seen v col := by
  intro tl hvr
  rcases hvr with ⟨hlen, hbounds, hpop, hsp, hcover, _, hadj⟩
  have hvr_tl : ValidRest a S r (used + popcount a col)
      (spent + vCost a col + hExtra a prev seen col) col (seen ||| col) tl := by
    refine ⟨by simp at hlen; omega, fun c hc => hbounds c (by simp [hc]), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [sumPopcount] at hpop; omega
    · simp only [spentCols] at hsp; omega
    · intro i hi
      rcases hcover i hi with h | ⟨c, hc, hbc⟩
      · left; rw [bit_lor, h, Bool.true_or]
      · rcases List.mem_cons.mp hc with rfl | hctl
        · left; rw [bit_lor, hbc, Bool.or_true]
        · right; exact ⟨c, hctl, hbc⟩
    · right
      intro col2 tl2 htl
      subst htl
      exact hadj.1
    · cases tl with
      | nil => trivial
      | cons _ _ => exact hadj.2
  have hne := hstep.2 tl hvr_tl
  have ⟨_, hfwd_ev⟩ := vecFwdCol_spec (col := col) hwf
  have hdot_eq : dotSum (2 ^ a) (v.eval a) (suffixCount a (col :: tl)) =
      dotSum (2 ^ a) ((vecFwdCol a col v).eval a) (suffixCount a tl) := by
    have h1 : dotSum (2 ^ a) ((vecFwdCol a col v).eval a) (suffixCount a tl) =
        dotSum (2 ^ a) (fwdCol a col (v.eval a)) (suffixCount a tl) := by
      unfold dotSum
      exact sumFin_congr (fun m hm => by rw [hfwd_ev m hm])
    rw [h1, dotSum_fwdCol]
    unfold dotSum
    exact sumFin_congr (fun m hm => by rw [bwdCol_suffixCount tl hm])
  rw [hdot_eq]
  exact hne

/-! ## Layer stack invariant: `LayersSound` -/

def LayersSound (a nb : Nat) : List VecTable → List VecTable → Prop
  | [], [] => True
  | w :: ws, agg :: aggs =>
    TableWSound a nb (ws.length + 1) w ∧
    TableAggSound a nb (aggs.length + 1) agg ∧
    LayersSound a nb ws aggs
  | _, _ => False

theorem layersSound_len {a nb : Nat} : ∀ {ws aggs : List VecTable},
    LayersSound a nb ws aggs → ws.length = aggs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [layersSound_len h]
  | _ :: _, [], h => h.elim
  | [], _ :: _, h => h.elim

/-! ## Legal children enumerator and pruned-bands check -/

def checkPrunedBands (a nb c srem q prev pruneBandMask : Nat)
    (curW : VecTable) (v : Vec) : Bool :=
  let K := 2 ^ nb - 1
  let prevBand := if Nat.beq prev 0 then 0 else bandMask a nb prev
  (List.range K).all (fun k =>
    if !Nat.beq prevBand 0 && Nat.beq (prevBand &&& (k + 1)) 0 then true
    else if bit pruneBandMask k then
      match curW.get 15 (packKey c srem q k) with
      | some uW => Nat.blt (v.dot uW) 2000
      | none => false
    else true)

def legalChildrenInBands (a S r used spent prev seen pruneBandMask : Nat)
    (nb : Nat) (bandCols : List (List (Nat × Nat × Nat))) : List (Nat × Nat × Nat) :=
  let c := 32 - used
  let K := 2 ^ nb - 1
  let prevBand := if Nat.beq prev 0 then 0 else bandMask a nb prev
  (List.range K).flatMap (fun k =>
    if (!Nat.beq prevBand 0 && Nat.beq (prevBand &&& (k + 1)) 0) || bit pruneBandMask k then []
    else
      (bandCols.getD k []).filterMap (fun item =>
        let col := item.1
        let pc := item.2.1
        let vc := item.2.2
        if Nat.ble pc c then
          let rem := c - pc
          if Nat.ble (r - 1) rem && Nat.ble rem ((r - 1) * a) &&
              (Nat.beq prev 0 || !Nat.beq (prev &&& col) 0) then
            let ns := spent + vc + hExtra a prev seen col
            if Nat.ble ns S then
              let seen2 := seen ||| col
              if Nat.ble (missingRows a seen2) rem then
                some (col, pc, ns)
              else none
            else none
          else none
        else none))

theorem validSearchState_of_branch {a nb S r used spent prev seen pruneBandMask : Nat}
    {trackEnds : Bool} {curW : VecTable} {v : Vec}
    {bandCols : List (List (Nat × Nat × Nat))}
    (ha : 0 < a) (hnb1 : 0 < nb) (hnb4 : nb ≤ 4) (hS8 : S < 8)
    (hbc : bandCols = mkBandCols a nb)
    (hwf : v.WF a)
    (hcurW : TableWSound a nb (r + 1) curW)
    (hpruned : checkPrunedBands a nb (32 - used) (S - spent)
        (reqQ trackEnds a seen) prev pruneBandMask curW v = true)
    (hchildren : ∀ item ∈ legalChildrenInBands a S (r + 1) used spent prev seen pruneBandMask nb bandCols,
        ValidChild a S (r + 1) used spent prev seen v item.1) :
    ValidSearchState a S (r + 1) used spent prev seen v := by
  refine ⟨hwf, fun rest hvr => ?_⟩
  cases rest with
  | nil => simp [ValidRest] at hvr
  | cons col tl =>
    rcases hvr with ⟨hlen, hbounds, hpop, hsp, hcover, hprev_inter, hadj⟩
    have ⟨hcol_pos, hcol_lt⟩ := hbounds col (by simp)
    have hbm_pos : 0 < bandMask a nb col := bandMask_pos hcol_pos hcol_lt
    have hbm_lt : bandMask a nb col < 2 ^ nb := bandMask_lt ha hnb1
    let k := bandMask a nb col - 1
    have hk_lt : k < 2 ^ nb - 1 := by omega
    have hK16 : 2 ^ nb - 1 ≤ 16 := by
      have : 2 ^ nb ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hnb4
      omega
    have hprev_compat : (if Nat.beq prev 0 then 0 else bandMask a nb prev) = 0 ∨
        0 < ((if Nat.beq prev 0 then 0 else bandMask a nb prev) &&& (k + 1)) := by
      by_cases hp0 : prev = 0
      · left; simp [hp0]
      · right
        have hbeq0 : Nat.beq prev 0 = false := by
          cases h : Nat.beq prev 0 with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h) hp0
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
        have hinter : 0 < (prev &&& col) := by
          rcases hprev_inter with h0 | h
          · exact absurd h0 hp0
          · exact h col tl rfl
        have hlt_and : (prev &&& col) < 2 ^ a := Nat.lt_of_le_of_lt Nat.and_le_right hcol_lt
        obtain ⟨i, hi, hbi⟩ := exists_bit_true_of_pos hinter hlt_and
        rw [bit_land, Bool.and_eq_true] at hbi
        have hbi_bm := bandMask_land_pos_of_common_bit (nb := nb) hi hbi.1 hbi.2
        have hkeq : k + 1 = bandMask a nb col := by omega
        rwa [hkeq]
    have hskip_false : (!Nat.beq (if Nat.beq prev 0 then 0 else bandMask a nb prev) 0 &&
        Nat.beq ((if Nat.beq prev 0 then 0 else bandMask a nb prev) &&& (k + 1)) 0) = false := by
      rcases hprev_compat with h0 | hpos
      · rw [h0]; rfl
      · cases h : Nat.beq ((if Nat.beq prev 0 then 0 else bandMask a nb prev) &&& (k + 1)) 0 with
        | false => simp
        | true => have := Nat.eq_of_beq_eq_true h; omega
    by_cases hpk : bit pruneBandMask k = true
    · -- Band `k` was pruned by `v.dot uW < 2000`!
      unfold checkPrunedBands at hpruned
      have hk_chk := List.all_eq_true.mp hpruned k (List.mem_range.mpr hk_lt)
      rw [hskip_false, if_neg (by decide), if_pos hpk] at hk_chk
      cases hw_opt : curW.get 15 (packKey (32 - used) (S - spent) (reqQ trackEnds a seen) k) with
      | none => rw [hw_opt] at hk_chk; simp at hk_chk
      | some uW =>
        rw [hw_opt] at hk_chk
        have hdot_lt : v.dot uW < 2000 := lt_of_blt_eq_true hk_chk
        have hvW := tableWSound_get hcurW (by omega) (by omega) (reqQ_lt trackEnds a seen) (by omega) hw_opt
        have hvs : ValidSuffix a nb (r + 1) (32 - used) (S - spent) (reqQ trackEnds a seen) k (col :: tl) := by
          refine ⟨hlen, hbounds, by omega, ?_, qSatisfied_reqQ ha hcover, hadj, col, tl, rfl, by omega⟩
          rw [spentCols_eq] at hsp; omega
        have hle : dotSum (2 ^ a) (v.eval a) (suffixCount a (col :: tl)) ≤
            dotSum (2 ^ a) (v.eval a) (uW.eval a) := by
          unfold dotSum
          apply sumFin_le_sumFin
          intro m hm
          exact Nat.mul_le_mul_left (v.eval a m) (hvW.2 (col :: tl) hvs m hm)
        rw [← Vec.dot_eq hwf hvW.1] at hle
        omega
    · -- Band `k` was NOT pruned; `(col, pc, ns)` is in `legalChildrenInBands`!
      have hpk_f : bit pruneBandMask k = false := Bool.eq_false_iff.mpr hpk
      have hmem_leg : (col, popcount a col, spent + vCost a col + hExtra a prev seen col) ∈
          legalChildrenInBands a S (r + 1) used spent prev seen pruneBandMask nb bandCols := by
        unfold legalChildrenInBands
        apply List.mem_flatMap.mpr
        refine ⟨k, List.mem_range.mpr hk_lt, ?_⟩
        rw [hskip_false, hpk_f, Bool.false_or, if_neg (by decide)]
        apply List.mem_filterMap.mpr
        have ⟨_, hmem_bc⟩ := mem_mkBandCols ha hnb1 hcol_pos hcol_lt
        rw [← hbc] at hmem_bc
        refine ⟨(col, popcount a col, vCost a col), hmem_bc, ?_⟩
        dsimp only
        simp only [sumPopcount, spentCols, List.length_cons] at hlen hpop hsp
        have hpc_le : popcount a col ≤ 32 - used := by omega
        have htl_bounds : ∀ c ∈ tl, 0 < c ∧ c < 2 ^ a := fun c hc => hbounds c (by simp [hc])
        have ⟨htl_lo, htl_hi⟩ := sumPopcount_bounds htl_bounds
        have hrem_eq : 32 - used - popcount a col = sumPopcount a tl := by omega
        have htl_len : tl.length = r := by omega
        have hprev_ok : (Nat.beq prev 0 || !Nat.beq (prev &&& col) 0) = true := by
          rcases hprev_inter with rfl | h
          · simp
          · have hpos := h col tl rfl
            cases h0 : Nat.beq (prev &&& col) 0 with
            | false => simp
            | true => have := Nat.eq_of_beq_eq_true h0; omega
        have hns_le : spent + vCost a col + hExtra a prev seen col ≤ S := by omega
        have hcover_tl : ∀ i < a, bit (seen ||| col) i = true ∨ ∃ c ∈ tl, bit c i = true := by
          intro i hi
          rcases hcover i hi with h | ⟨c, hc, hbc⟩
          · left; rw [bit_lor, h, Bool.true_or]
          · rcases List.mem_cons.mp hc with rfl | hctl
            · left; rw [bit_lor, hbc, Bool.or_true]
            · right; exact ⟨c, hctl, hbc⟩
        have hmiss_le : missingRows a (seen ||| col) ≤ 32 - used - popcount a col := by
          rw [hrem_eq]
          exact missingRows_le_sumPopcount_of_cover hcover_tl
        have hb1 : Nat.ble (popcount a col) (32 - used) = true := by simp [Nat.ble_eq, hpc_le]
        have hb2 : (Nat.ble (r + 1 - 1) (32 - used - popcount a col) &&
            Nat.ble (32 - used - popcount a col) ((r + 1 - 1) * a) &&
            (Nat.beq prev 0 || !Nat.beq (prev &&& col) 0)) = true := by
          simp [Nat.ble_eq, hrem_eq, ← htl_len, htl_lo, htl_hi, hprev_ok]
        have hb3 : Nat.ble (spent + vCost a col + hExtra a prev seen col) S = true := by
          simp [Nat.ble_eq, hns_le]
        have hb4 : Nat.ble (missingRows a (seen ||| col)) (32 - used - popcount a col) = true := by
          simp [Nat.ble_eq, hmiss_le]
        rw [if_pos hb1, if_pos hb2, if_pos hb3, if_pos hb4]
      exact hchildren _ hmem_leg tl ⟨hlen, hbounds, hpop, hsp, hcover, hprev_inter, hadj⟩

/-! ## Computable `SearchCert` checker and soundness -/

inductive SearchCert where
  | dead
  | leaf
  | pruneAgg
  | branch (pruneBandMask : Nat) (children : List SearchCert)
  deriving Repr

mutual
  def checkSearchCert (a : Nat) (trackEnds : Bool) (nb S : Nat)
      (bandCols : List (List (Nat × Nat × Nat))) :
      List VecTable → List VecTable →
      Nat → Nat → Nat → Nat → Vec → SearchCert → Bool
    | _, _, _, _, _, _, v, .dead => v.isZero
    | [], [], used, _, _, _, v, .leaf => Nat.beq used 32 && !Nat.beq v.lane0 2000
    | _ :: _, curAgg :: _, used, spent, prev, seen, v, .pruneAgg =>
      if Nat.beq prev 0 then false
      else
        let c := 32 - used
        let srem := S - spent
        let q := reqQ trackEnds a seen
        let bp := bandMask a nb prev - 1
        match curAgg.get 15 (packKey c srem q bp) with
        | some uAgg => Nat.blt (v.dot uAgg) 2000
        | none => false
    | curW :: ws, _ :: aggs, used, spent, prev, seen, v, .branch pruneBandMask children =>
      let r := ws.length + 1
      let c := 32 - used
      let srem := S - spent
      let q := reqQ trackEnds a seen
      checkPrunedBands a nb c srem q prev pruneBandMask curW v &&
      checkChildrenList a trackEnds nb S bandCols ws aggs used spent prev seen v
        (legalChildrenInBands a S r used spent prev seen pruneBandMask nb bandCols) children
    | _, _, _, _, _, _, _, _ => false

  def checkChildrenList (a : Nat) (trackEnds : Bool) (nb S : Nat)
      (bandCols : List (List (Nat × Nat × Nat)))
      (ws aggs : List VecTable)
      (used spent prev seen : Nat) (v : Vec) :
      List (Nat × Nat × Nat) → List SearchCert → Bool
    | [], [] => true
    | (col, pc, ns) :: restCols, cert :: restCerts =>
      checkSearchCert a trackEnds nb S bandCols ws aggs
        (used + pc) ns col (seen ||| col) (vecFwdCol a col v) cert &&
      checkChildrenList a trackEnds nb S bandCols ws aggs
        used spent prev seen v restCols restCerts
    | _, _ => false
end

theorem checkSearchCert_sound_aux {a : Nat} {trackEnds : Bool} {nb S : Nat}
    {bandCols : List (List (Nat × Nat × Nat))}
    (ha : 0 < a) (hnb1 : 0 < nb) (hnb4 : nb ≤ 4) (hS8 : S < 8)
    (hbc : bandCols = mkBandCols a nb) :
    ∀ (ws aggs : List VecTable),
      LayersSound a nb ws aggs →
      ∀ (used spent prev seen : Nat) (v : Vec) (cert : SearchCert),
        v.WF a →
        (prev = 0 ∨ (0 < prev ∧ prev < 2 ^ a)) →
        checkSearchCert a trackEnds nb S bandCols ws aggs used spent prev seen v cert = true →
        ValidSearchState a S ws.length used spent prev seen v := by
  intro ws
  induction ws with
  | nil =>
    intro aggs hls used spent prev seen v cert hwf _ hchk
    cases aggs with
    | cons _ _ => exact hls.elim
    | nil =>
      cases cert with
      | dead =>
        simp only [checkSearchCert] at hchk
        refine ⟨hwf, fun rest _ => ?_⟩
        have hz : dotSum (2 ^ a) (v.eval a) (suffixCount a rest) = 0 := by
          unfold dotSum
          have h0 : ∀ m < 2 ^ a, v.eval a m * suffixCount a rest m = 0 := fun m _ => by
            rw [Vec.isZero_sound hwf hchk m, Nat.zero_mul]
          rw [sumFin_congr h0, sumFin_zero]
        omega
      | leaf =>
        simp only [checkSearchCert, Bool.and_eq_true, Bool.not_eq_true'] at hchk
        refine ⟨hwf, fun rest hvr => ?_⟩
        have hnil : rest = [] := by
          cases rest with | nil => rfl | cons _ _ => simp [ValidRest] at hvr
        subst hnil
        have hdot : dotSum (2 ^ a) (v.eval a) (suffixCount a []) = v.lane0 := by
          have hsuf : suffixCount a [] = e0Vec := rfl
          rw [hsuf, dotSum_e0_right, Vec.lane0_eq hwf]
        rw [hdot]
        intro heq
        have hbeq : Nat.beq v.lane0 2000 = true := by simp [heq]
        rw [hbeq] at hchk
        exact absurd hchk.2 (by decide)
      | pruneAgg => simp [checkSearchCert] at hchk
      | branch _ _ => simp [checkSearchCert] at hchk
  | cons curW ws ih =>
    intro aggs hls used spent prev seen v cert hwf hprev_b hchk
    cases aggs with
    | nil => exact hls.elim
    | cons curAgg aggs =>
      rcases hls with ⟨hcurW, hcurAgg, hls_tail⟩
      have hlen_eq := layersSound_len hls_tail
      rw [← hlen_eq] at hcurAgg
      cases cert with
      | dead =>
        simp only [checkSearchCert] at hchk
        refine ⟨hwf, fun rest _ => ?_⟩
        have hz : dotSum (2 ^ a) (v.eval a) (suffixCount a rest) = 0 := by
          unfold dotSum
          have h0 : ∀ m < 2 ^ a, v.eval a m * suffixCount a rest m = 0 := fun m _ => by
            rw [Vec.isZero_sound hwf hchk m, Nat.zero_mul]
          rw [sumFin_congr h0, sumFin_zero]
        omega
      | leaf => simp [checkSearchCert] at hchk
      | pruneAgg =>
        simp only [checkSearchCert] at hchk
        by_cases hp0 : prev = 0
        · simp [hp0] at hchk
        · have hbeq0 : Nat.beq prev 0 = false := by
            cases h : Nat.beq prev 0 with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true h) hp0
          rw [if_neg (by simp [hbeq0])] at hchk
          rcases hprev_b with h0 | ⟨hp_pos, hp_lt⟩
          · exact absurd h0 hp0
          · have hbm_p_pos : 0 < bandMask a nb prev := bandMask_pos hp_pos hp_lt
            have hbm_p_lt : bandMask a nb prev < 2 ^ nb := bandMask_lt ha hnb1
            have hK16 : 2 ^ nb - 1 ≤ 16 := by
              have : 2 ^ nb ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hnb4
              omega
            let bp := bandMask a nb prev - 1
            cases hagg_opt : curAgg.get 15 (packKey (32 - used) (S - spent) (reqQ trackEnds a seen) bp) with
            | none => rw [hagg_opt] at hchk; simp at hchk
            | some uAgg =>
              rw [hagg_opt] at hchk
              have hdot_lt : v.dot uAgg < 2000 := lt_of_blt_eq_true hchk
              have hvAgg := tableAggSound_get hcurAgg (by omega) (by omega)
                (reqQ_lt trackEnds a seen) (by omega) hagg_opt
              refine ⟨hwf, fun rest hvr => ?_⟩
              cases rest with
              | nil => simp [ValidRest] at hvr
              | cons col tl =>
                rcases hvr with ⟨hlen, hbounds, hpop, hsp, hcover, hprev_inter, hadj⟩
                have ⟨hcol_pos, hcol_lt⟩ := hbounds col (by simp)
                have hbm_c_pos : 0 < bandMask a nb col := bandMask_pos hcol_pos hcol_lt
                have hbm_c_lt : bandMask a nb col < 2 ^ nb := bandMask_lt ha hnb1
                let nx := bandMask a nb col - 1
                have hinter : 0 < (prev &&& col) := by
                  rcases hprev_inter with h0 | h
                  · exact absurd h0 hp0
                  · exact h col tl rfl
                have hlt_and : (prev &&& col) < 2 ^ a := Nat.lt_of_le_of_lt Nat.and_le_right hcol_lt
                obtain ⟨i, hi, hbi⟩ := exists_bit_true_of_pos hinter hlt_and
                rw [bit_land, Bool.and_eq_true] at hbi
                have hband_inter : 0 < ((bp + 1) &&& (nx + 1)) := by
                  have hb1 : bp + 1 = bandMask a nb prev := by omega
                  have hb2 : nx + 1 = bandMask a nb col := by omega
                  rw [hb1, hb2]
                  exact bandMask_land_pos_of_common_bit (nb := nb) hi hbi.1 hbi.2
                have hvs : ValidSuffix a nb (ws.length + 1) (32 - used) (S - spent)
                    (reqQ trackEnds a seen) nx (col :: tl) := by
                  refine ⟨hlen, hbounds, by omega, ?_, qSatisfied_reqQ ha hcover, hadj,
                    col, tl, rfl, by omega⟩
                  rw [spentCols_eq] at hsp; omega
                have hle : dotSum (2 ^ a) (v.eval a) (suffixCount a (col :: tl)) ≤
                    dotSum (2 ^ a) (v.eval a) (uAgg.eval a) := by
                  unfold dotSum
                  apply sumFin_le_sumFin
                  intro m hm
                  exact Nat.mul_le_mul_left (v.eval a m)
                    (hvAgg.2 nx (by omega) hband_inter (col :: tl) hvs m hm)
                rw [← Vec.dot_eq hwf hvAgg.1] at hle
                omega
      | branch pruneBandMask children =>
        simp only [checkSearchCert, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hpruned, hch_chk⟩
        have hch_all : ∀ (colsList : List (Nat × Nat × Nat)) (certsList : List SearchCert),
            (∀ item ∈ colsList,
              0 < item.1 ∧ item.1 < 2 ^ a ∧
              item.2.1 = popcount a item.1 ∧
              item.2.2 = spent + vCost a item.1 + hExtra a prev seen item.1) →
            checkChildrenList a trackEnds nb S bandCols ws aggs used spent prev seen v colsList certsList = true →
            ∀ item ∈ colsList, ValidChild a S (ws.length + 1) used spent prev seen v item.1 := by
          intro colsList
          induction colsList with
          | nil => intro _ _ _ _ hm; simp at hm
          | cons hd tl ihc =>
            intro certsList hinfo hcl
            cases certsList with
            | nil => simp [checkChildrenList] at hcl
            | cons c0 cs =>
              simp only [checkChildrenList, Bool.and_eq_true] at hcl
              intro item hitem
              rcases List.mem_cons.mp hitem with rfl | htl_m
              · have ⟨hpos, hlt, hpc_eq, hns_eq⟩ := hinfo item (by simp)
                have hstep := ih aggs hls_tail (used + item.2.1) item.2.2 item.1 (seen ||| item.1)
                  (vecFwdCol a item.1 v) c0 (vecFwdCol_spec hwf).1 (Or.inr ⟨hpos, hlt⟩) hcl.1
                rw [hpc_eq, hns_eq] at hstep
                exact validChild_of_validSearchState_step hwf hstep
              · exact ihc cs (fun x hx => hinfo x (by simp [hx])) hcl.2 item htl_m
        have hinfo_leg : ∀ item ∈ legalChildrenInBands a S (ws.length + 1) used spent prev seen pruneBandMask nb bandCols,
            0 < item.1 ∧ item.1 < 2 ^ a ∧
            item.2.1 = popcount a item.1 ∧
            item.2.2 = spent + vCost a item.1 + hExtra a prev seen item.1 := by
          intro item hitem
          unfold legalChildrenInBands at hitem
          rcases List.mem_flatMap.mp hitem with ⟨k, _, hfm⟩
          by_cases hskip : ((!Nat.beq (if Nat.beq prev 0 then 0 else bandMask a nb prev) 0 &&
              Nat.beq ((if Nat.beq prev 0 then 0 else bandMask a nb prev) &&& (k + 1)) 0) ||
              bit pruneBandMask k) = true
          · rw [if_pos hskip] at hfm; simp at hfm
          · rw [if_neg hskip] at hfm
            rcases List.mem_filterMap.mp hfm with ⟨raw, hraw_mem, hraw_eq⟩
            -- `raw ∈ (mkBandCols a nb).getD k []`
            rw [hbc] at hraw_mem
            have hraw_info : 0 < raw.1 ∧ raw.1 < 2 ^ a ∧ raw.2.1 = popcount a raw.1 ∧ raw.2.2 = vCost a raw.1 := by
              unfold mkBandCols at hraw_mem
              rw [List.getD_eq_getElem?_getD] at hraw_mem
              cases hget : ((List.range (2 ^ nb - 1)).map (fun k =>
                  (((List.range (2 ^ a - 1)).map (· + 1)).filter (fun col => bandMask a nb col == k + 1)).map
                    (mkColInfo a)))[k]? with
              | none => rw [hget] at hraw_mem; simp at hraw_mem
              | some lst =>
                rw [hget] at hraw_mem
                simp only [Option.getD_some] at hraw_mem
                have hlt_k : k < 2 ^ nb - 1 := by
                  apply Classical.byContradiction
                  intro hge
                  have hnone : ((List.range (2 ^ nb - 1)).map (fun k =>
                      (((List.range (2 ^ a - 1)).map (· + 1)).filter (fun col => bandMask a nb col == k + 1)).map
                        (mkColInfo a)))[k]? = none :=
                    List.getElem?_eq_none (by simp; omega)
                  rw [hnone] at hget; simp at hget
                rw [List.getElem?_eq_getElem (by simp; exact hlt_k)] at hget
                simp only [Option.some.injEq, List.getElem_map, List.getElem_range] at hget
                rw [← hget] at hraw_mem
                rcases List.mem_map.mp hraw_mem with ⟨c, hc, rfl⟩
                rcases List.mem_filter.mp hc with ⟨hc_r, _⟩
                rcases List.mem_map.mp hc_r with ⟨t, ht, rfl⟩
                have ht_lt : t < 2 ^ a - 1 := List.mem_range.mp ht
                dsimp only [mkColInfo]
                exact ⟨by omega, by omega, rfl, rfl⟩
            dsimp only at hraw_eq
            split at hraw_eq
            · split at hraw_eq
              · split at hraw_eq
                · split at hraw_eq
                  · simp only [Option.some.injEq] at hraw_eq
                    subst hraw_eq
                    exact ⟨hraw_info.1, hraw_info.2.1, hraw_info.2.2.1, by rw [hraw_info.2.2.2]⟩
                  · simp at hraw_eq
                · simp at hraw_eq
              · simp at hraw_eq
            · simp at hraw_eq
        exact validSearchState_of_branch ha hnb1 hnb4 hS8 hbc hwf hcurW hpruned
          (hch_all _ children hinfo_leg hch_chk)

/-! ## Parallel slice verifier for splitting ANY branch node across Lean files -/

theorem checkChildrenSlice_sound {a : Nat} {trackEnds : Bool} {nb S : Nat}
    {bandCols : List (List (Nat × Nat × Nat))}
    {ws aggs : List VecTable}
    {used spent prev seen : Nat} {v : Vec}
    (ha : 0 < a) (hnb1 : 0 < nb) (hnb4 : nb ≤ 4) (hS8 : S < 8)
    (hbc : bandCols = mkBandCols a nb)
    (hls : LayersSound a nb ws aggs)
    (hwf : v.WF a)
    {sliceCols : List (Nat × Nat × Nat)} {sliceCerts : List SearchCert}
    (hinfo : ∀ item ∈ sliceCols,
      0 < item.1 ∧ item.1 < 2 ^ a ∧
      item.2.1 = popcount a item.1 ∧
      item.2.2 = spent + vCost a item.1 + hExtra a prev seen item.1)
    (hchk : checkChildrenList a trackEnds nb S bandCols ws aggs used spent prev seen v sliceCols sliceCerts = true) :
    ∀ item ∈ sliceCols, ValidChild a S (ws.length + 1) used spent prev seen v item.1 := by
  induction sliceCols generalizing sliceCerts with
  | nil => intro _ hm; simp at hm
  | cons hd tl ih =>
    cases sliceCerts with
    | nil => simp [checkChildrenList] at hchk
    | cons c0 cs =>
      simp only [checkChildrenList, Bool.and_eq_true] at hchk
      intro item hitem
      rcases List.mem_cons.mp hitem with rfl | htl
      · have ⟨hpos, hlt, hpc_eq, hns_eq⟩ := hinfo item (by simp)
        have hstep := checkSearchCert_sound_aux ha hnb1 hnb4 hS8 hbc ws aggs hls
          (used + item.2.1) item.2.2 item.1 (seen ||| item.1) (vecFwdCol a item.1 v) c0
          (vecFwdCol_spec hwf).1 (Or.inr ⟨hpos, hlt⟩) hchk.1
        rw [hpc_eq, hns_eq] at hstep
        exact validChild_of_validSearchState_step hwf hstep
      · exact ih (fun x hx => hinfo x (by simp [hx])) hchk.2 item htl

def checkSliceInfo (a spent prev seen : Nat) (sliceCols : List (Nat × Nat × Nat)) : Bool :=
  sliceCols.all (fun item =>
    Nat.blt 0 item.1 && Nat.blt item.1 (2 ^ a) &&
    Nat.beq item.2.1 (popcount a item.1) &&
    Nat.beq item.2.2 (spent + vCost a item.1 + hExtra a prev seen item.1))

theorem checkSliceInfo_sound {a spent prev seen : Nat} {sliceCols : List (Nat × Nat × Nat)}
    (h : checkSliceInfo a spent prev seen sliceCols = true) :
    ∀ item ∈ sliceCols,
      0 < item.1 ∧ item.1 < 2 ^ a ∧
      item.2.1 = popcount a item.1 ∧
      item.2.2 = spent + vCost a item.1 + hExtra a prev seen item.1 := by
  intro item hitem
  have h1 := List.all_eq_true.mp h item hitem
  simp only [Bool.and_eq_true] at h1
  exact ⟨lt_of_blt_eq_true h1.1.1.1, lt_of_blt_eq_true h1.1.1.2,
    Nat.eq_of_beq_eq_true h1.1.2, Nat.eq_of_beq_eq_true h1.2⟩

/-! # Top-level box certification theorem (with `E ≤ 46` Pillar 2 split) -/

theorem box_ne_2000_of_validRoot {a b : Nat}
    (hsum : a + b ≤ 17)
    (hroot : ValidSearchState a (17 - a - b) b 0 0 0 0 (Vec.e0 a)) :
    ∀ cells : List Cell,
      cells.Pairwise (fun x y => cellLt x y = true) →
      BoardConnected cells →
      cells.length = 32 →
      InTrueBox (a : Int) (b : Int) cells →
      TilingCount cells ≠ 2000 := by
  intro cells hs hc hlen htrue
  by_cases hedge : edgeCount cells ≤ 46
  · exact pillar2_low_edge_ne_2000 cells hs hc hlen hedge
  · have hn : cells.Nodup := hs.imp (fun h => cellLt_ne h)
    have hspec := boardCols_spec hsum hn hc hlen htrue (by omega)
    have hvr : ValidRest a (17 - a - b) b 0 0 0 0 (boardCols a b cells) :=
      ⟨hspec.len, hspec.bounds, by simpa using hspec.pop_sum, by simpa using hspec.spent_le,
        fun i hi => Or.inr (hspec.all_rows i hi), Or.inl rfl, hspec.adj_inter⟩
    have hne := hroot.2 (boardCols a b cells) hvr
    have ⟨_, he0_ev⟩ := Vec.e0_spec a
    have hdot_eq : dotSum (2 ^ a) ((Vec.e0 a).eval a) (suffixCount a (boardCols a b cells)) =
        TilingCount cells := by
      have h1 : dotSum (2 ^ a) ((Vec.e0 a).eval a) (suffixCount a (boardCols a b cells)) =
          dotSum (2 ^ a) e0Vec (suffixCount a (boardCols a b cells)) := by
        unfold dotSum
        exact sumFin_congr (fun m hm => by rw [he0_ev m hm])
      rw [h1, dotSum_e0_left, suffixCount_zero_eq_tilingCount, hspec.tiling_eq]
    rwa [hdot_eq] at hne

end PhaseDSwar
