import Domino32.Basic
namespace Domino32

def rightCell (p : Cell) : Cell := (p.1, p.2 + (1 : Int))
def leftCell (p : Cell) : Cell := (p.1, p.2 - (1 : Int))
def upCell (p : Cell) : Cell := (p.1 + (1 : Int), p.2)
def downCell (p : Cell) : Cell := (p.1 - (1 : Int), p.2)
def transposeCell (p : Cell) : Cell := (p.2, p.1)

def horizontalEdges (cells : List Cell) : Nat :=
  cells.countP (fun p => decide (rightCell p ∈ cells))
def verticalEdges (cells : List Cell) : Nat :=
  cells.countP (fun p => decide (upCell p ∈ cells))
def horizontalRuns (cells : List Cell) : Nat :=
  cells.countP (fun p => decide (leftCell p ∉ cells))
def verticalRuns (cells : List Cell) : Nat :=
  cells.countP (fun p => decide (downCell p ∉ cells))
def horizontalEnds (cells : List Cell) : Nat :=
  cells.countP (fun p => decide (rightCell p ∉ cells))

theorem left_right (p : Cell) : leftCell (rightCell p) = p := by
  apply Prod.ext <;> simp [leftCell, rightCell]
theorem right_left (p : Cell) : rightCell (leftCell p) = p := by
  apply Prod.ext <;> simp [leftCell, rightCell]
theorem right_ne (p : Cell) : rightCell p ≠ p := by
  intro h
  have hc := congrArg Prod.snd h
  simp [rightCell] at hc
  omega

theorem rightCell_injective (p q : Cell) (h : rightCell p = rightCell q) : p = q := by
  have hh := congrArg leftCell h
  simpa only [left_right] using hh

theorem leftCell_injective (p q : Cell) (h : leftCell p = leftCell q) : p = q := by
  have hh := congrArg rightCell h
  simpa only [right_left] using hh

private theorem left_eq_cons {p q : Cell} (h : leftCell q = p) : q = rightCell p := by
  have hh := congrArg (fun z => rightCell z) h
  simpa only [right_left q] using hh

private theorem right_eq_cons {p q : Cell} (h : rightCell q = p) : q = leftCell p := by
  have hh := congrArg (fun z => leftCell z) h
  simpa only [left_right q] using hh

private theorem not_mem_erase_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    (a : α) (l : List α) (h : l.Nodup) : a ∉ l.erase a := by
  intro ha
  have hp : l.Perm (a :: l.erase a) := List.perm_cons_erase (List.mem_of_mem_erase ha)
  have hn : (a :: l.erase a).Nodup := hp.nodup_iff.mp h
  exact (List.nodup_cons.mp hn).1 ha

theorem countP_add_present_of_not_mem {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (pred : α → Bool) (a : α) (l : List α) (ha : a ∈ l) (h : l.Nodup) (hpa : pred a = false) :
    l.countP (fun x => pred x || decide (x = a)) = l.countP pred + 1 := by
  have hp : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
  rw [List.Perm.countP_eq (fun x => pred x || decide (x = a)) hp]
  rw [List.Perm.countP_eq pred hp]
  simp only [List.countP_cons, hpa, decide_true, Bool.or_true, if_true]
  have hc : (l.erase a).countP (fun x => pred x || decide (x = a)) =
      (l.erase a).countP pred := by
    apply List.countP_congr
    intro x hx
    have hxne : x ≠ a := by
      intro he
      subst x
      exact not_mem_erase_of_nodup a l h hx
    simp [hxne]
  rw [hc]
  simp [hpa]

private theorem countP_add_present_of_mem {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (pred : α → Bool) (a : α) (l : List α) (hpa : pred a = true) :
    l.countP (fun x => pred x || decide (x = a)) = l.countP pred := by
  apply List.countP_congr
  intro x hx
  by_cases he : x = a
  · subst x
    simp [hpa]
  · simp [he]

private theorem countP_add_absent {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (pred : α → Bool) (a : α) (l : List α) (ha : a ∉ l) :
    l.countP (fun x => pred x || decide (x = a)) = l.countP pred := by
  apply List.countP_congr
  intro x hx
  have hxne : x ≠ a := by
    intro he
    subst x
    exact ha hx
  simp [hxne]

theorem countP_present_absent {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (pred : α → Bool) (l : List α) :
    l.countP pred + l.countP (fun x => !pred x) = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.countP_cons, List.length_cons]
    cases h : pred a <;> simp [h] <;> omega




theorem countP_remove_present {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (pred : α → Bool) (a : α) (l : List α) (ha : a ∈ l) (h : l.Nodup) (hpa : pred a = true) :
    l.countP (fun x => pred x && !decide (x = a)) + 1 = l.countP pred := by
  have hp : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
  rw [List.Perm.countP_eq (fun x => pred x && !decide (x = a)) hp]
  rw [List.Perm.countP_eq pred hp]
  simp only [List.countP_cons, hpa, decide_true, Bool.and_false, if_false, if_true]
  have hc : (l.erase a).countP (fun x => pred x && !decide (x = a)) =
      (l.erase a).countP pred := by
    apply List.countP_congr
    intro x hx
    have hxne : x ≠ a := by
      intro he
      subst x
      exact not_mem_erase_of_nodup a l h hx
    simp [hxne]
  rw [hc]
  simp

theorem horizontalRuns_cons (p : Cell) (rest : List Cell) (hp : p ∉ rest)
    (hn : rest.Nodup) :
    (p :: rest).countP (fun q => decide (leftCell q ∉ p :: rest)) =
      rest.countP (fun q => decide (leftCell q ∉ rest)) +
        (if leftCell p ∈ rest then 0 else 1) -
        (if rightCell p ∈ rest then 1 else 0) := by
  have hmem (q : Cell) (hq : q ∈ rest) :
      ((decide (leftCell q ∉ p :: rest)) = true ↔
       ((decide (leftCell q ∉ rest)) && !decide (q = rightCell p)) = true) := by
    by_cases he : q = rightCell p
    · subst q
      have hm : leftCell (rightCell p) ∈ p :: rest := by
        rw [left_right p]
        exact List.mem_cons_self
      simp [hm]
    · have hm : leftCell q ∈ p :: rest ↔ leftCell q ∈ rest := by
        constructor
        · intro h
          rcases List.mem_cons.mp h with heq | h
          · exact (he (left_eq_cons heq)).elim
          · exact h
        · intro h
          exact List.mem_cons.mpr (Or.inr h)
      simp [he, hm]
  by_cases hlp : leftCell p ∈ rest
  · simp only [List.countP_cons]
    have hpstart : leftCell p ∈ p :: rest := List.mem_cons.mpr (Or.inr hlp)
    simp only [hpstart, decide_false, if_false, hlp, if_true, Nat.zero_add, Nat.add_zero]
    rw [List.countP_congr (fun q hq => hmem q hq)]
    by_cases hrp : rightCell p ∈ rest
    · have hremove := countP_remove_present
        (fun q => decide (leftCell q ∉ rest)) (rightCell p) rest hrp hn (by
          simp only [decide_eq_true_eq]
          intro hm
          exact hp (Eq.mp (congrArg (fun z : Cell => z ∈ rest) (left_right p)) hm))
      have hrem : rest.countP (fun q => decide (leftCell q ∉ rest) &&
          !decide (q = rightCell p)) + 1 =
          rest.countP (fun q => decide (leftCell q ∉ rest)) := hremove
      simp only [hrp, if_true]
      have hfalse : (if (decide ¬True) = true then 1 else 0) = (0 : Nat) := by decide
      rw [hfalse]
      change rest.countP (fun q => decide (leftCell q ∉ rest) &&
          !decide (q = rightCell p)) + 0 =
        rest.countP (fun q => decide (leftCell q ∉ rest)) - 1
      omega
    · have hnone : rest.countP
          (fun q => decide (leftCell q ∉ rest) && !decide (q = rightCell p)) =
          rest.countP (fun q => decide (leftCell q ∉ rest)) := by
        apply List.countP_congr
        intro q hq
        have hne : q ≠ rightCell p := by
          intro he
          subst q
          exact hrp hq
        simp [hne]
      rw [hnone]
      simp [hrp]
  · have hpstart : leftCell p ∉ p :: rest := by
      intro hm
      rcases List.mem_cons.mp hm with heq | hm
      · have hc := congrArg Prod.snd heq
        simp [leftCell] at hc
        omega
      · exact hlp hm
    simp only [List.countP_cons, hpstart, decide_true, if_true, hlp, if_false]
    rw [List.countP_congr (fun q hq => hmem q hq)]
    by_cases hrp : rightCell p ∈ rest
    · have hremove := countP_remove_present
        (fun q => decide (leftCell q ∉ rest)) (rightCell p) rest hrp hn (by
          simp only [decide_eq_true_eq]
          intro hm
          exact hp (Eq.mp (congrArg (fun z : Cell => z ∈ rest) (left_right p)) hm))
      simp only [hrp, if_true]
      have hrem : rest.countP (fun q => decide (leftCell q ∉ rest) &&
          !decide (q = rightCell p)) + 1 =
          rest.countP (fun q => decide (leftCell q ∉ rest)) := hremove
      have htrue : (if (decide ¬False) = true then 1 else 0) = (1 : Nat) := by decide
      rw [htrue]
      change rest.countP (fun q => decide (leftCell q ∉ rest) &&
          !decide (q = rightCell p)) + 1 =
        rest.countP (fun q => decide (leftCell q ∉ rest)) + 1 - 1
      omega
    · have hnone : rest.countP
          (fun q => decide (leftCell q ∉ rest) && !decide (q = rightCell p)) =
          rest.countP (fun q => decide (leftCell q ∉ rest)) := by
        apply List.countP_congr
        intro q hq
        have hne : q ≠ rightCell p := by
          intro he
          subst q
          exact hrp hq
        simp [hne]
      rw [hnone]
      simp [hrp]




/-- Right and left directed perimeter counts are equal for every finite list:
    they are complementary counts of the corresponding directed adjacencies. -/
theorem horizontal_perimeter_complement (cells : List Cell) :
    horizontalEdges cells + cells.countP (fun p => decide (rightCell p ∉ cells)) =
      cells.length := by
  have hc : cells.countP (fun p => !decide (rightCell p ∈ cells)) =
      cells.countP (fun p => decide (rightCell p ∉ cells)) := by
    apply List.countP_congr
    intro p hp
    by_cases h : rightCell p ∈ cells <;> simp [h]
  unfold horizontalEdges
  rw [← hc]
  exact countP_present_absent (fun p => decide (rightCell p ∈ cells)) cells

/-- Vertical directed perimeter complement, with no connectedness hypothesis. -/
theorem vertical_perimeter_complement (cells : List Cell) :
    verticalEdges cells + cells.countP (fun p => decide (upCell p ∉ cells)) =
      cells.length := by
  have hc : cells.countP (fun p => !decide (upCell p ∈ cells)) =
      cells.countP (fun p => decide (upCell p ∉ cells)) := by
    apply List.countP_congr
    intro p hp
    by_cases h : upCell p ∈ cells <;> simp [h]
  unfold verticalEdges
  rw [← hc]
  exact countP_present_absent (fun p => decide (upCell p ∈ cells)) cells

/-- The 24 ordered true-bounding-box dimensions, written as integer pairs. -/
def boxDimensions24 : List (Int × Int) :=
  [(4, 8), (5, 7), (6, 6), (4, 9), (5, 8), (6, 7),
   (4, 10), (5, 9), (4, 11), (4, 13), (5, 12), (6, 11),
   (7, 10), (8, 9), (4, 12), (5, 11), (6, 10), (7, 9),
   (8, 8), (5, 10), (6, 9), (7, 8), (6, 8), (7, 7)]

theorem boxDimensions24_length : boxDimensions24.length = 24 := by rfl

/-- Exact integer arithmetic behind the 24-box enumeration. -/
theorem mem_boxDimensions24_iff (a b : Int) :
    (a, b) ∈ boxDimensions24 ↔ 4 ≤ a ∧ a ≤ b ∧ 32 ≤ a*b ∧ a+b ≤ 17 := by
  constructor
  · intro h
    simp [boxDimensions24] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h
    all_goals rcases h with ⟨rfl, rfl⟩ <;> decide
  · intro h
    rcases h with ⟨ha, hab, hprod, hsum⟩
    have ha_cases : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
    rcases ha_cases with rfl | rfl | rfl | rfl | rfl <;>
      simp [boxDimensions24] <;> omega

/-- The integer form of the perimeter/sigma reduction at 32 cells. -/
theorem edge_47_iff_sigma_le (E a b sigma : Int)
    (hperim : 2*(32:Int) - E = a+b+sigma) :
    E ≥ 47 ↔ a+b+sigma ≤ 17 := by
  omega

/-- The same reduction for natural-number counts, without hidden casting. -/
theorem edge_47_iff_sigma_le_nat (E a b sigma : Nat)
    (hperim : 2*(32:Int) - (E:Int) = (a:Int)+(b:Int)+(sigma:Int)) :
    E ≥ 47 ↔ a+b+sigma ≤ 17 := by
  have hi := edge_47_iff_sigma_le (E:Int) (a:Int) (b:Int) (sigma:Int) hperim
  omega

end Domino32
