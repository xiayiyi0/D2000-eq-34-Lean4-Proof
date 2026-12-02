import Domino32.Invariance

namespace Domino32

/-- The short direction is the second coordinate, as in `normalizeToStrip`. -/
def InStrip (cells : List Cell) : Prop :=
  ∀ p ∈ cells, 0 ≤ p.2 ∧ p.2 < 3

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

 theorem fib_seventeen : fib 17 = 1597 := by decide

private theorem fib_le_succ (n : Nat) : fib n ≤ fib (n + 1) := by
  cases n with
  | zero => decide
  | succ n =>
    change fib (n + 1) ≤ fib n + fib (n + 1)
    omega

private theorem strip_subset {a b : List Cell} (hb : InStrip b)
    (hsub : ∀ p ∈ a, p ∈ b) : InStrip a :=
  fun p hp => hb p (hsub p hp)

private theorem filter_unique_nodup {p q : Cell} {l : List Cell}
    (hn : l.Nodup) (hq : q ∈ l) (ha : adjacent p q = true)
    (hu : ∀ x ∈ l, adjacent p x = true → x = q) :
    l.filter (adjacent p) = [q] := by
  induction l with
  | nil => simp at hq
  | cons x xs ih =>
    rcases List.nodup_cons.mp hn with ⟨hx, hxs⟩
    by_cases he : x = q
    · subst x
      have hz : xs.filter (adjacent p) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy hay
        exact hx ((hu y (by simp [hy]) hay) ▸ hy)
      simp [ha, hz]
    · have hq' : q ∈ xs := (List.mem_cons.mp hq).resolve_left (fun h => he h.symm)
      have hnax : ¬ adjacent p x = true := fun h => he (hu x (by simp) h)
      rw [List.filter_cons_of_neg hnax]
      exact ih hxs hq' (fun y hy => hu y (by simp [hy]))

private theorem count_forced {cells : List Cell} (hn : cells.Nodup)
    {p q : Cell} (hp : p ∈ cells) (hq : q ∈ cells) (ha : adjacent p q = true)
    (hu : ∀ x ∈ cells, adjacent p x = true → x = q) :
    TilingCount cells = TilingCount ((cells.erase p).erase q) := by
  have hqp : q ≠ p := fun h => adjacent_ne ha h.symm
  have hq' : q ∈ cells.erase p := (List.mem_erase_of_ne hqp).mpr hq
  rw [tilingCount_perm hn (List.perm_cons_erase hp)]
  rw [TilingCount, matchingEnum.eq_2,
    filter_unique_nodup (hn.erase p) hq' ha
      (fun x hx => hu x (List.mem_of_mem_erase hx))]
  simp [TilingCount]

private theorem count_isolated {cells : List Cell} (hn : cells.Nodup)
    {p : Cell} (hp : p ∈ cells)
    (hu : ∀ x ∈ cells, ¬ adjacent p x = true) : TilingCount cells = 0 := by
  rw [tilingCount_perm hn (List.perm_cons_erase hp)]
  have hf : (cells.erase p).filter (adjacent p) = [] :=
    List.filter_eq_nil_iff.mpr (fun x hx => hu x (List.mem_of_mem_erase hx))
  rw [TilingCount, matchingEnum.eq_2, hf]
  rfl

private theorem consecutive_second {p : Cell} {rest : List Cell}
    (hs : (p :: rest).Pairwise (fun a b => cellLt a b = true))
    (hv : (p.1, p.2 + 1) ∈ rest) :
    ∃ tail, rest = (p.1, p.2 + 1) :: tail := by
  cases rest with
  | nil => simp at hv
  | cons q tail =>
    rcases List.mem_cons.mp hv with he | hv
    · exact ⟨tail, by rw [he]⟩
    · have hpq := head_lt_of_sorted hs (List.mem_cons_self)
      have hqv := head_lt_of_sorted hs.tail hv
      simp only [cellLt, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hpq hqv
      omega

private theorem no_forward_bound {n k : Nat}
    (ih : ∀ j, j < n → ∀ cells : List Cell,
      cells.Pairwise (fun a b => cellLt a b = true) →
      InStrip cells → cells.length = 2 * j → TilingCount cells ≤ fib (j + 1))
    (hk : k ≤ n) (hkpos : 0 < k) {a : Cell} {rest : List Cell}
    (hs : (a :: rest).Pairwise (fun p q => cellLt p q = true))
    (hstrip : InStrip (a :: rest)) (hlen : (a :: rest).length = 2 * k)
    (hno : (a.1, a.2 + 1) ∉ rest) : TilingCount (a :: rest) ≤ fib k := by
  by_cases hh : (a.1 + 1, a.2) ∈ rest
  · have hadj : adjacent a (a.1 + 1, a.2) = true := by
      simp [adjacent, Cell.row, Cell.col]
    have he := tilingCount_unique_neighbor hs hh hadj (by
      intro q hq ha
      exact (forced_domino_unique hs hq ha).resolve_left (fun h => hno (h ▸ hq)))
    rw [he]
    have hl := (List.perm_cons_erase hh).length_eq
    simp only [List.length_cons] at hl hlen
    have hb := ih (k - 1) (by omega) (rest.erase (a.1 + 1, a.2))
      (hs.tail.erase _) (strip_subset hstrip (by
        intro q hq
        exact List.mem_cons_of_mem _ (List.mem_of_mem_erase hq))) (by omega)
    have hi : k - 1 + 1 = k := by omega
    simpa only [hi] using hb
  · have hf : rest.filter (adjacent a) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq ha
      rcases forced_domino_unique hs hq ha with h | h
      · exact hno (h ▸ hq)
      · exact hh (h ▸ hq)
    rw [TilingCount, matchingEnum.eq_2, hf]
    exact Nat.zero_le _

/-- Removing one of the first dominoes forces a second one on a strip of width three. -/
theorem three_row_fibonacci (n : Nat) (cells : List Cell)
    (hs : cells.Pairwise (fun a b => cellLt a b = true))
    (hstrip : InStrip cells) (hlen : cells.length = 2 * n) :
    TilingCount cells ≤ fib (n + 1) := by
  induction n using Nat.strongRecOn generalizing cells with
  | ind n ih =>
    cases cells with
    | nil =>
      have hn : n = 0 := by simp only [List.length_nil] at hlen; omega
      subst n
      rw [tilingCount_nil]
      decide
    | cons p rest =>
      have hn : 0 < n := by simp only [List.length_cons] at hlen; omega
      by_cases hv : (p.1, p.2 + 1) ∈ rest
      · obtain ⟨tail, rfl⟩ := consecutive_second hs hv
        let v : Cell := (p.1, p.2 + 1)
        let h : Cell := (p.1 + 1, p.2)
        change (p :: v :: tail).Pairwise _ at hs
        change InStrip (p :: v :: tail) at hstrip
        change (p :: v :: tail).length = 2 * n at hlen
        by_cases hh : h ∈ tail
        · have hv' : v ∈ v :: tail := by simp
          have hh' : h ∈ v :: tail := by simp [hh]
          have hne : v ≠ h := by
            intro he
            have := congrArg Prod.fst he
            dsimp [v, h] at this
            omega
          have hlt : cellLt v h = true := by
            simp only [cellLt, v, h, Cell.row, Cell.col, Bool.or_eq_true,
              Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            omega
          have hrec := tilingCount_two_neighbors hs hv' hh'
            (by simp [adjacent, v, Cell.row, Cell.col])
            (by simp [adjacent, h, Cell.row, Cell.col]) hne hlt
            (fun q hq ha => forced_domino_unique hs hq ha)
          have herase : (v :: tail).erase h = v :: tail.erase h := by
            rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using hne)]
          rw [List.erase_cons_head, herase] at hrec
          rw [hrec]
          have hlh := (List.perm_cons_erase hh).length_eq
          simp only [List.length_cons] at hlen hlh
          have hn2 : 2 ≤ n := by omega
          have hlenA : tail.length = 2 * (n - 1) := by omega
          have hlenB : (v :: tail.erase h).length = 2 * (n - 1) := by
            simp only [List.length_cons]; omega
          have hsA := hs.tail.tail
          have hsB := hs.tail.erase h
          change ((v :: tail).erase h).Pairwise (fun a b => cellLt a b = true) at hsB
          rw [herase] at hsB
          have htA : InStrip tail := strip_subset hstrip (by
            intro q hq; simp [hq])
          have htB : InStrip (v :: tail.erase h) := strip_subset hstrip (by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · simp
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_erase hq)))
          have hbA := ih (n - 1) (by omega) tail hsA htA hlenA
          have hbB := ih (n - 1) (by omega) (v :: tail.erase h) hsB htB hlenB
          have hi : n - 1 + 1 = n := by omega
          rw [hi] at hbA hbB
          have hf : fib (n + 1) = fib (n - 1) + fib n := by
            have he : n + 1 = (n - 1) + 2 := by omega
            rw [he, fib]
            rw [hi]
          by_cases hthird : ∃ t ∈ tail, t.1 = p.1
          · obtain ⟨t, ht, htr⟩ := hthird
            cases tail with
            | nil => simp at ht
            | cons r rs =>
              have hv_r := head_lt_of_sorted hs.tail (List.mem_cons_self)
              have hr_t : cellLe r t = true := by
                rcases List.mem_cons.mp ht with rfl | ht
                · exact cellLe_refl _
                · exact cellLt_le (head_lt_of_sorted hsA ht)
              have hpr := hstrip p (by simp)
              have hrr := hstrip r (by simp)
              have hrcol : r.2 = 2 := by
                simp only [cellLt, cellLe, Cell.row, Cell.col, Bool.or_eq_true,
                  Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, v] at hv_r hr_t
                omega
              have hno : (r.1, r.2 + 1) ∉ rs := by
                intro hm
                have hz := hstrip (r.1, r.2 + 1) (by simp [hm])
                omega
              have hforce := no_forward_bound ih (by omega : n - 1 ≤ n)
                (by omega : 0 < n - 1) hsA htA hlenA hno
              rw [hf]
              omega
          · have hno : (v.1, v.2 + 1) ∉ tail.erase h := by
              intro hm
              have hm' := List.mem_of_mem_erase hm
              apply hthird
              exact ⟨(v.1, v.2 + 1), hm', rfl⟩
            have hforce := no_forward_bound ih (by omega : n - 1 ≤ n)
              (by omega : 0 < n - 1) hsB htB hlenB hno
            rw [hf]
            omega
        · have hh' : h ∉ v :: tail := by simp [hh, Ne.symm (show v ≠ h by
            intro he
            have := congrArg Prod.fst he
            dsimp [v, h] at this
            omega)]
          have he := tilingCount_unique_neighbor hs (List.mem_cons_self)
            (by simp [adjacent, v, Cell.row, Cell.col]) (by
              intro q hq ha
              exact (forced_domino_unique hs hq ha).resolve_right (fun he => hh' (by
                change q = h at he
                simpa only [he] using hq)))
          rw [List.erase_cons_head] at he
          rw [he]
          have hb := ih (n - 1) (by omega) tail hs.tail.tail
            (strip_subset hstrip (by intro q hq; simp [hq])) (by
              simp only [List.length_cons] at hlen; omega)
          have hi : n - 1 + 1 = n := by omega
          rw [hi] at hb
          exact Nat.le_trans hb (fib_le_succ n)
      · exact Nat.le_trans (no_forward_bound ih (Nat.le_refl _) hn hs hstrip hlen hv)
          (fib_le_succ n)

 theorem three_row_32_bound {cells : List Cell}
    (hs : cells.Pairwise (fun a b => cellLt a b = true))
    (hstrip : InStrip cells) (hlen : cells.length = 32) :
    TilingCount cells ≤ 1597 := by
  have h := three_row_fibonacci 16 cells hs hstrip (by omega)
  change TilingCount cells ≤ fib 17 at h
  simpa only [fib_seventeen] using h

 theorem three_row_32_ne_2000 {cells : List Cell}
    (hs : cells.Pairwise (fun a b => cellLt a b = true))
    (hstrip : InStrip cells) (hlen : cells.length = 32) :
    TilingCount cells ≠ 2000 := by
  have h := three_row_32_bound hs hstrip hlen
  omega

end Domino32
