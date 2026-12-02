import Domino32.Counting
import Domino32.Matching

namespace Domino32

/-! # Pure-kernel width-5 row-profile DP certified equal to `TilingCount` -/

def hasBit (m c : Nat) : Bool := (m / 2 ^ c) % 2 == 1

def clearBit (m c : Nat) : Nat := if hasBit m c then m - 2 ^ c else m

def leastBit (m : Nat) : Nat :=
  if hasBit m 0 then 0
  else if hasBit m 1 then 1
  else if hasBit m 2 then 2
  else if hasBit m 3 then 3
  else 4

def rowCols (m : Nat) : List Nat :=
  [0, 1, 2, 3, 4].filter (fun c => hasBit m c)

def rowCells (r : Int) (m : Nat) : List Cell :=
  (rowCols m).map (fun (c : Nat) => (r, (c : Int)))

def boardOfMasks (r : Int) : List Nat → List Cell
  | [] => []
  | m :: ms => rowCells r m ++ boardOfMasks (r + 1) ms

/-! ## Finite bitmask facts (discharged purely in kernel by `decide` on `Fin 32`) -/

private theorem clearBit_lt_fin :
    ∀ m : Fin 32, m.val ≠ 0 → clearBit m.val (leastBit m.val) < m.val := by
  decide

private theorem clearBit_two_lt_fin :
    ∀ m : Fin 32, m.val ≠ 0 → leastBit m.val + 1 < 5 →
      hasBit m.val (leastBit m.val + 1) = true →
      clearBit (clearBit m.val (leastBit m.val)) (leastBit m.val + 1) < m.val := by
  decide

private theorem clearBit_le_fin :
    ∀ (m : Fin 32) (c : Fin 5), clearBit m.val c.val ≤ m.val := by
  decide

private theorem leastBit_lt_5_fin :
    ∀ m : Fin 32, leastBit m.val < 5 := by
  decide

private theorem rowCols_cons_fin :
    ∀ m : Fin 32, m.val ≠ 0 →
      rowCols m.val = leastBit m.val :: rowCols (clearBit m.val (leastBit m.val)) := by
  decide

private theorem rowCols_erase_fin :
    ∀ (m : Fin 32) (c : Fin 5), hasBit m.val c.val = true →
      (rowCols m.val).erase c.val = rowCols (clearBit m.val c.val) := by
  decide

private theorem rowCols_not_mem_fin :
    ∀ (m : Fin 32) (c : Fin 5), hasBit m.val c.val = false →
      c.val ∉ rowCols m.val := by
  decide

private theorem rowCols_filter_horiz_fin :
    ∀ m : Fin 32, m.val ≠ 0 →
      (rowCols (clearBit m.val (leastBit m.val))).filter
        (fun c' => decide (c' = leastBit m.val + 1 ∨ leastBit m.val = c' + 1)) =
      if leastBit m.val + 1 < 5 && hasBit m.val (leastBit m.val + 1) then
        [leastBit m.val + 1]
      else [] := by
  decide

private theorem rowCols_filter_vert_fin :
    ∀ (nextM : Fin 32) (c : Fin 5),
      (rowCols nextM.val).filter (fun c' => decide (c' = c.val)) =
      if hasBit nextM.val c.val then [c.val] else [] := by
  decide

private theorem hasBit_clearBit_succ_fin :
    ∀ m : Fin 32, m.val ≠ 0 → leastBit m.val + 1 < 5 →
      hasBit m.val (leastBit m.val + 1) = true →
      hasBit (clearBit m.val (leastBit m.val)) (leastBit m.val + 1) = true := by
  decide

def bitCount (m : Nat) : Nat := (rowCols m).length

private theorem bitCount_le_5_fin : ∀ m : Fin 32, bitCount m.val ≤ 5 := by
  decide

private theorem bitCount_zero_iff_fin : ∀ m : Fin 32, bitCount m.val = 0 ↔ m.val = 0 := by
  decide

private theorem bitCount_clearBit_lt_fin :
    ∀ m : Fin 32, m.val ≠ 0 → bitCount (clearBit m.val (leastBit m.val)) < bitCount m.val := by
  decide

private theorem bitCount_clearBit_two_lt_fin :
    ∀ m : Fin 32, m.val ≠ 0 → leastBit m.val + 1 < 5 →
      hasBit m.val (leastBit m.val + 1) = true →
      bitCount (clearBit (clearBit m.val (leastBit m.val)) (leastBit m.val + 1)) < bitCount m.val := by
  decide

/-! ## Profile DP definition (structurally recursive for fast pure-kernel reduction) -/

def stepCountAux (nextCount : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, m, nextM => if m = 0 then nextCount nextM else 0
  | fuel + 1, m, nextM =>
    if m = 0 then
      nextCount nextM
    else if m < 32 then
      let c := leastBit m
      let m1 := clearBit m c
      let horiz :=
        if c + 1 < 5 && hasBit m (c + 1) then
          stepCountAux nextCount fuel (clearBit m1 (c + 1)) nextM
        else 0
      let vert :=
        if hasBit nextM c then
          stepCountAux nextCount fuel m1 (clearBit nextM c)
        else 0
      horiz + vert
    else 0

def stepCount (nextCount : Nat → Nat) (m nextM : Nat) : Nat :=
  stepCountAux nextCount 5 m nextM

def rowDP : List Nat → List Nat
  | [] => (List.range 32).map (fun m => stepCount (fun _ => 1) m 0)
  | nextM :: rest =>
    let prev := rowDP rest
    (List.range 32).map (fun m => stepCount (fun k => prev.getD k 0) m nextM)

def profileDP : List Nat → Nat
  | [] => 1
  | m :: rest => (rowDP rest).getD m 0

/-! ## Equivalence between `profileDP` and `TilingCount` -/

theorem rowCells_zero (r : Int) : rowCells r 0 = [] := rfl

theorem rowCells_cons {r : Int} {m : Nat} (hm : m < 32) (hm0 : m ≠ 0) :
    rowCells r m = (r, (leastBit m : Int)) :: rowCells r (clearBit m (leastBit m)) := by
  unfold rowCells
  rw [rowCols_cons_fin ⟨m, hm⟩ hm0, List.map_cons]

theorem mem_rowCells_row {r : Int} {m : Nat} {p : Cell} (hp : p ∈ rowCells r m) : p.1 = r := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
  rfl

theorem boardOfMasks_row_ge : ∀ {r : Int} {ms : List Nat} {p : Cell},
    p ∈ boardOfMasks r ms → r ≤ p.1
  | _, [], _, hp => by simp [boardOfMasks] at hp
  | r, m :: ms, p, hp => by
    simp only [boardOfMasks, List.mem_append] at hp
    rcases hp with h1 | h2
    · have := mem_rowCells_row h1; omega
    · have := boardOfMasks_row_ge h2; omega

theorem erase_rowCells {r : Int} {m c : Nat} (hm : m < 32) (hc : c < 5) (hbit : hasBit m c = true) :
    (rowCells r m).erase (r, (c : Int)) = rowCells r (clearBit m c) := by
  unfold rowCells
  have hinj : ∀ a b : Nat, (r, (a : Int)) = (r, (b : Int)) → a = b := by
    intro a b h
    have h2 := congrArg Prod.snd h
    omega
  have herase : ∀ (l : List Nat),
      (l.map (fun (x : Nat) => (r, (x : Int)))).erase (r, (c : Int)) =
        (l.erase c).map (fun (x : Nat) => (r, (x : Int))) := by
    intro l
    induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons, List.erase_cons]
      by_cases hxc : x = c
      · subst x; simp
      · have hne : ((r, (x : Int)) == (r, (c : Int))) = false := by
          apply beq_false_of_ne
          intro heq; exact hxc (hinj x c heq)
        have hne' : (x == c) = false := beq_false_of_ne hxc
        simp [hne, hne', ih]
  rw [herase, rowCols_erase_fin ⟨m, hm⟩ ⟨c, hc⟩ hbit]

theorem erase_append_of_mem {α : Type} [BEq α] [LawfulBEq α] {a : α} {l₁ l₂ : List α}
    (ha : a ∈ l₁) : (l₁ ++ l₂).erase a = l₁.erase a ++ l₂ := by
  induction l₁ with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.cons_append, List.erase_cons]
    by_cases hxa : x = a
    · subst x; simp
    · have hne : (x == a) = false := beq_false_of_ne hxa
      simp [hne, ih ((List.mem_cons.mp ha).resolve_left (fun h => hxa h.symm))]

theorem erase_append_of_not_mem {α : Type} [BEq α] [LawfulBEq α] {a : α} {l₁ l₂ : List α}
    (ha : a ∉ l₁) : (l₁ ++ l₂).erase a = l₁ ++ l₂.erase a := by
  induction l₁ with
  | nil => simp
  | cons x rest ih =>
    have hxa : x ≠ a := fun h => ha (by simp [h])
    have hrest : a ∉ rest := fun h => ha (by simp [h])
    simp only [List.cons_append, List.erase_cons, beq_false_of_ne hxa, Bool.false_eq_true, ↓reduceIte]
    rw [ih hrest]

theorem filter_rowCells_same_row (r : Int) (m : Nat) (hm : m < 32) (hm0 : m ≠ 0) :
    (rowCells r (clearBit m (leastBit m))).filter (fun q => adjacent (r, (leastBit m : Int)) q) =
      if leastBit m + 1 < 5 && hasBit m (leastBit m + 1) then
        [(r, ((leastBit m + 1 : Nat) : Int))]
      else [] := by
  unfold rowCells
  rw [List.filter_map]
  have hfn : ((fun q => adjacent (r, (leastBit m : Int)) q) ∘ fun (c' : Nat) => (r, (c' : Int))) =
      (fun (c' : Nat) => decide (c' = leastBit m + 1 ∨ leastBit m = c' + 1)) := by
    funext c'
    apply Bool.eq_iff_iff.mpr
    simp [adjacent, Cell.row, Cell.col]
    omega
  rw [hfn, rowCols_filter_horiz_fin ⟨m, hm⟩ hm0]
  split <;> rfl

theorem filter_rowCells_next_row (r : Int) (nextM c : Nat) (hnm : nextM < 32) (hc : c < 5) :
    (rowCells (r + 1) nextM).filter (fun q => adjacent (r, (c : Int)) q) =
      if hasBit nextM c then [(r + 1, (c : Int))] else [] := by
  unfold rowCells
  rw [List.filter_map]
  have hfn : ((fun q => adjacent (r, (c : Int)) q) ∘ fun (c' : Nat) => (r + 1, (c' : Int))) =
      (fun (c' : Nat) => decide (c' = c)) := by
    funext c'
    apply Bool.eq_iff_iff.mpr
    simp [adjacent, Cell.row, Cell.col]
    omega
  rw [hfn, rowCols_filter_vert_fin ⟨nextM, hnm⟩ ⟨c, hc⟩]
  split <;> rfl

theorem filter_tail_none {r : Int} {c : Nat} {tail : List Cell}
    (htail : ∀ p ∈ tail, r + 2 ≤ p.1) :
    tail.filter (fun q => adjacent (r, (c : Int)) q) = [] := by
  induction tail with
  | nil => rfl
  | cons x rest ih =>
    have hx := htail x (by simp)
    have hne : adjacent (r, (c : Int)) x = false := by
      apply Bool.eq_false_iff.mpr
      intro ha
      simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
      omega
    rw [List.filter_cons_of_neg (by simp [hne])]
    exact ih (fun p hp => htail p (by simp [hp]))

theorem mem_rowCells_iff {r : Int} {m c : Nat} (hc : c < 5) :
    (r, (c : Int)) ∈ rowCells r m ↔ hasBit m c = true := by
  unfold rowCells rowCols
  constructor
  · intro h
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp h
    have hx2 : x = c := by
      have := congrArg Prod.snd heq; omega
    subst x
    exact (List.mem_filter.mp hx).2
  · intro hbit
    apply List.mem_map.mpr
    refine ⟨c, List.mem_filter.mpr ⟨?_, hbit⟩, rfl⟩
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp

/-- Core correctness theorem for `stepCountAux`: it computes the exact `TilingCount`. -/
theorem stepCountAux_correct {r : Int} {tail : List Cell}
    (htail : ∀ p ∈ tail, r + 2 ≤ p.1)
    (nextCount : Nat → Nat) :
    ∀ fuel : Nat, ∀ m : Nat, m < 32 → bitCount m ≤ fuel →
      ∀ nextM : Nat, nextM < 32 →
      (∀ k, k ≤ nextM → nextCount k = TilingCount (rowCells (r + 1) k ++ tail)) →
      stepCountAux nextCount fuel m nextM =
        TilingCount (rowCells r m ++ rowCells (r + 1) nextM ++ tail) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hm hbc nextM _ hnext
    have hm0 : m = 0 := by
      have h0 : bitCount m = 0 := by omega
      exact (bitCount_zero_iff_fin ⟨m, hm⟩).mp h0
    subst hm0
    simp only [stepCountAux, ↓reduceIte, rowCells_zero, List.nil_append]
    exact hnext nextM (Nat.le_refl _)
  | succ fuel ih =>
    intro m hm hbc nextM hnm hnext
    by_cases hm0 : m = 0
    · subst hm0
      simp only [stepCountAux, ↓reduceIte, rowCells_zero, List.nil_append]
      exact hnext nextM (Nat.le_refl _)
    · simp only [stepCountAux, hm0, ↓reduceIte, hm]
      let c := leastBit m
      have hc5 : c < 5 := leastBit_lt_5_fin ⟨m, hm⟩
      let m1 := clearBit m c
      have hm1_lt : m1 < m := clearBit_lt_fin ⟨m, hm⟩ hm0
      have hm1_32 : m1 < 32 := by omega
      have hbc1 : bitCount m1 ≤ fuel := by
        have hlt : bitCount m1 < bitCount m := bitCount_clearBit_lt_fin ⟨m, hm⟩ hm0
        omega
      have hcons := rowCells_cons (r := r) hm hm0
      let restCells := rowCells r m1 ++ rowCells (r + 1) nextM ++ tail
      have hboard : rowCells r m ++ rowCells (r + 1) nextM ++ tail = (r, (c : Int)) :: restCells := by
        rw [hcons]; simp [restCells, c, m1]
      rw [hboard, TilingCount, matchingEnum_cons_eq_flatMap]
      have hfilter : restCells.filter (fun q => adjacent (r, (c : Int)) q) =
          (if c + 1 < 5 && hasBit m (c + 1) then [(r, ((c + 1 : Nat) : Int))] else []) ++
          (if hasBit nextM c then [(r + 1, (c : Int))] else []) := by
        simp only [restCells, List.filter_append]
        rw [filter_rowCells_same_row r m hm hm0,
            filter_rowCells_next_row r nextM c hnm hc5,
            filter_tail_none htail,
            List.append_nil]
      rw [hfilter, List.flatMap_append, List.length_append]
      congr 1
      · -- Horizontal branch
        by_cases h1 : c + 1 < 5 ∧ hasBit m (c + 1) = true
        · have hb1 : (decide (c + 1 < 5) && hasBit m (c + 1)) = true := by simp [h1.1, h1.2]
          change (if (decide (c + 1 < 5) && hasBit m (c + 1)) = true then
              stepCountAux nextCount fuel (clearBit m1 (c + 1)) nextM else 0) = _
          rw [if_pos hb1]
          simp only [hb1, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, firstFiber_length]
          have hbit_m1 : hasBit m1 (c + 1) = true :=
            hasBit_clearBit_succ_fin ⟨m, hm⟩ hm0 h1.1 h1.2
          have hmem_m1 : (r, ((c + 1 : Nat) : Int)) ∈ rowCells r m1 :=
            (mem_rowCells_iff h1.1).mpr hbit_m1
          have herase : restCells.erase (r, ((c + 1 : Nat) : Int)) =
              rowCells r (clearBit m1 (c + 1)) ++ rowCells (r + 1) nextM ++ tail := by
            simp only [restCells, List.append_assoc]
            rw [erase_append_of_mem hmem_m1, erase_rowCells hm1_32 h1.1 hbit_m1]
          rw [herase]
          have hm2_lt : clearBit m1 (c + 1) < m :=
            clearBit_two_lt_fin ⟨m, hm⟩ hm0 h1.1 h1.2
          have hbc2 : bitCount (clearBit m1 (c + 1)) ≤ fuel := by
            have hlt : bitCount (clearBit m1 (c + 1)) < bitCount m :=
              bitCount_clearBit_two_lt_fin ⟨m, hm⟩ hm0 h1.1 h1.2
            omega
          exact ih (clearBit m1 (c + 1)) (by omega) hbc2 nextM hnm hnext
        · have hb1 : (decide (c + 1 < 5) && hasBit m (c + 1)) = false := by
            cases hc1 : decide (c + 1 < 5) with
            | false => rfl
            | true =>
              simp only [decide_eq_true_eq] at hc1
              have hbf : hasBit m (c + 1) = false := by
                cases hb : hasBit m (c + 1) with
                | false => rfl
                | true => exact absurd ⟨hc1, hb⟩ h1
              simp [hbf]
          change (if (decide (c + 1 < 5) && hasBit m (c + 1)) = true then
              stepCountAux nextCount fuel (clearBit m1 (c + 1)) nextM else 0) = _
          simp [hb1]
      · -- Vertical branch
        by_cases h2 : hasBit nextM c = true
        · rw [if_pos h2]
          simp only [h2, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            firstFiber_length]
          have hnot_m1 : (r + 1, (c : Int)) ∉ rowCells r m1 := by
            intro hm'
            have := mem_rowCells_row hm'
            omega
          have hmem_next : (r + 1, (c : Int)) ∈ rowCells (r + 1) nextM :=
            (mem_rowCells_iff hc5).mpr h2
          have herase : restCells.erase (r + 1, (c : Int)) =
              rowCells r m1 ++ rowCells (r + 1) (clearBit nextM c) ++ tail := by
            simp only [restCells, List.append_assoc]
            rw [erase_append_of_not_mem hnot_m1, erase_append_of_mem hmem_next,
                erase_rowCells hnm hc5 h2]
          rw [herase]
          have hnm'_le : clearBit nextM c ≤ nextM := clearBit_le_fin ⟨nextM, hnm⟩ ⟨c, hc5⟩
          exact ih m1 hm1_32 hbc1 (clearBit nextM c) (by omega)
            (fun k hk => hnext k (Nat.le_trans hk hnm'_le))
        · have h2f : hasBit nextM c = false := Bool.eq_false_iff.mpr h2
          rw [if_neg h2]
          simp [h2f]

theorem stepCount_correct {r : Int} {tail : List Cell}
    (htail : ∀ p ∈ tail, r + 2 ≤ p.1)
    (nextCount : Nat → Nat)
    (m : Nat) (hm : m < 32) (nextM : Nat) (hnm : nextM < 32)
    (hnext : ∀ k, k ≤ nextM → nextCount k = TilingCount (rowCells (r + 1) k ++ tail)) :
    stepCount nextCount m nextM =
      TilingCount (rowCells r m ++ rowCells (r + 1) nextM ++ tail) :=
  stepCountAux_correct htail nextCount 5 m hm (bitCount_le_5_fin ⟨m, hm⟩) nextM hnm hnext

theorem getD_map_range {α : Type} (f : Nat → α) (n k : Nat) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]

theorem rowDP_correct : ∀ (ms : List Nat) (r : Int),
    (∀ k ∈ ms, k < 32) →
    ∀ m : Nat, m < 32 →
      (rowDP ms).getD m 0 = TilingCount (boardOfMasks r (m :: ms)) := by
  intro ms
  induction ms with
  | nil =>
    intro r _ m hm
    simp only [rowDP]
    rw [getD_map_range _ 32 m 0 hm]
    have h := stepCount_correct (r := r) (tail := []) (by simp) (fun _ => 1) m hm 0 (by omega)
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0
        simp [rowCells_zero, tilingCount_nil])
    simpa [boardOfMasks, rowCells_zero] using h
  | cons nextM rest ih =>
    intro r hall m hm
    have hnm : nextM < 32 := hall nextM (by simp)
    have hrest : ∀ k ∈ rest, k < 32 := fun k hk => hall k (by simp [hk])
    simp only [rowDP]
    rw [getD_map_range _ 32 m 0 hm]
    have h := stepCount_correct (r := r) (tail := boardOfMasks (r + 2) rest)
      (fun p hp => boardOfMasks_row_ge hp)
      (fun k => (rowDP rest).getD k 0)
      m hm nextM hnm
      (fun k hk => by
        have := ih (r + 1) hrest k (by omega)
        simpa [boardOfMasks, Int.add_assoc] using this)
    simpa [boardOfMasks, List.append_assoc, Int.add_assoc] using h

/-- General correctness of `profileDP` for any width-5 board encoded as row bitmasks. -/
theorem profileDP_eq_tilingCount {r : Int} {ms : List Nat}
    (hall : ∀ k ∈ ms, k < 32) :
    profileDP ms = TilingCount (boardOfMasks r ms) := by
  cases ms with
  | nil => simp [profileDP, boardOfMasks, tilingCount_nil]
  | cons m rest =>
    exact rowDP_correct rest r (fun k hk => hall k (by simp [hk])) m (hall m (by simp))

end Domino32
