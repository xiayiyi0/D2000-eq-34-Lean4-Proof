import Domino32.Invariance

namespace Domino32

inductive Reachable (cells : List Cell) (p : Cell) : Cell → Prop
  | refl : Reachable cells p p
  | step {q r : Cell} : Reachable cells p q → q ∈ cells → r ∈ cells →
      adjacent q r = true → Reachable cells p r

theorem mem_eraseDupsBy_loop {α : Type} [BEq α] [LawfulBEq α]
    {a : α} : ∀ (l acc : List α),
      a ∈ List.eraseDupsBy.loop (· == ·) l acc ↔ a ∈ l ∨ a ∈ acc := by
  intro l
  induction l with
  | nil => intro acc; simp [List.eraseDupsBy.loop]
  | cons b l ih =>
    intro acc
    simp only [List.eraseDupsBy.loop]
    split
    · rename_i h
      have hb : b ∈ acc := by
        simp only [List.any_eq_true, beq_iff_eq] at h
        rcases h with ⟨x, hx, hbx⟩
        exact hbx ▸ hx
      rw [ih]
      simp only [List.mem_cons]
      constructor
      · intro h'
        rcases h' with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
      · intro h'
        rcases h' with h' | h'
        · rcases h' with rfl | h'
          · exact Or.inr hb
          · exact Or.inl h'
        · exact Or.inr h'
    · rename_i h
      have hb : b ∉ acc := by
        intro hb
        have hh : acc.any (fun x => b == x) = true := by
          simp only [List.any_eq_true, beq_iff_eq]
          exact ⟨b, hb, rfl⟩
        rw [h] at hh
        contradiction
      rw [ih]
      simp only [List.mem_cons]
      constructor
      · intro h'
        rcases h' with h' | h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inl (Or.inl h')
        · exact Or.inr h'
      · intro h'
        rcases h' with h' | h'
        · rcases h' with rfl | h'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h'
        · exact Or.inr (Or.inr h')

theorem mem_eraseDups {α : Type} [BEq α] [LawfulBEq α]
    {a : α} {l : List α} : a ∈ l.eraseDups ↔ a ∈ l := by
  change a ∈ List.eraseDupsBy.loop (· == ·) l [] ↔ a ∈ l
  rw [mem_eraseDupsBy_loop]
  simp

theorem connectedStep_sound {cells seen : List Cell} {p q : Cell}
    (h : ∀ r ∈ seen, r ∈ cells ∧ Reachable cells p r)
    (hq : q ∈ connectedStep cells seen) : q ∈ cells ∧ Reachable cells p q := by
  have hq' := mem_eraseDups.mp hq
  rcases List.mem_append.mp hq' with hq' | hq'
  · exact h q hq'
  · have hf := List.mem_filter.mp hq'
    simp only [List.any_eq_true] at hf
    rcases hf.2 with ⟨r, hr, ha⟩
    exact ⟨hf.1, Reachable.step (h r hr).2 (h r hr).1 hf.1 ha⟩

theorem connectedFuel_sound {cells : List Cell} {p : Cell} :
    ∀ (fuel : Nat) (seen : List Cell),
      (∀ r ∈ seen, r ∈ cells ∧ Reachable cells p r) →
      ∀ q ∈ connectedFuel cells fuel seen, q ∈ cells ∧ Reachable cells p q := by
  intro fuel
  induction fuel with
  | zero => exact fun seen h => h
  | succ fuel ih =>
    intro seen h q hq
    apply ih (connectedStep cells seen) (fun r hr => connectedStep_sound h hr)
    exact hq

end Domino32

namespace Domino32

inductive PathFrom (cells : List Cell) : Cell → List Cell → Prop
  | single {p : Cell} : p ∈ cells → PathFrom cells p [p]
  | cons {p : Cell} (q : Cell) (path : List Cell) :
      p ∈ cells → adjacent p q = true → q ∈ cells → PathFrom cells q (q :: path) →
      PathFrom cells p (p :: q :: path)

theorem pathFrom_head {cells : List Cell} {p : Cell} {path : List Cell}
    (h : PathFrom cells p path) : path.head? = some p := by
  cases h <;> rfl

theorem pathFrom_mem {cells : List Cell} {p : Cell} {path : List Cell}
    (h : PathFrom cells p path) : ∀ x ∈ path, x ∈ cells := by
  induction h with
  | single hp => intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact hp
  | @cons p q path hp ha hq h ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact ih x hx

theorem pathFrom_path {cells : List Cell} {p : Cell} {path : List Cell}
    (h : PathFrom cells p path) : CellPath path := by
  induction h with
  | single hp => exact trivial
  | @cons p q path hp ha hq h ih => exact ⟨ha, ih⟩

theorem pathFrom_append {cells : List Cell} {p q r : Cell} {path : List Cell}
    (h : PathFrom cells p path) (he : path.getLast? = some q)
    (hr : r ∈ cells) (ha : adjacent q r = true) :
    PathFrom cells p (path ++ [r]) := by
  induction h with
  | @single p hp =>
    simp only [List.getLast?_singleton, Option.some.injEq] at he
    subst q
    exact PathFrom.cons r [] hp ha hr (PathFrom.single hr)
  | @cons p s path hp hadj hs h ih =>
    rw [List.cons_append]
    exact PathFrom.cons s (path ++ [r]) hp hadj hs (ih he)

theorem reachable_to_pathFrom {cells : List Cell} {p q : Cell}
    (hp : p ∈ cells) (h : Reachable cells p q) :
    ∃ path, PathFrom cells p path ∧ path.getLast? = some q := by
  induction h with
  | refl => exact ⟨[p], PathFrom.single hp, rfl⟩
  | @step q r h hq hr ha ih =>
    rcases ih with ⟨path, hp', hend⟩
    exact ⟨path ++ [r], pathFrom_append hp' hend hr ha, by simp⟩

theorem pathFrom_reverse {cells : List Cell} {p q : Cell} {path : List Cell}
    (h : PathFrom cells p path) (he : path.getLast? = some q) :
    PathFrom cells q path.reverse := by
  induction h with
  | @single p hp =>
    simp only [List.getLast?_singleton, Option.some.injEq] at he
    subst q
    exact PathFrom.single hp
  | @cons p s path hp hadj hs h ih =>
    have hend : (s :: path).getLast? = some q := he
    have ht := ih hend
    have hlast : (s :: path).reverse.getLast? = some s := by
      simpa using (pathFrom_head (p := s) h)
    have hrev : PathFrom cells q ((s :: path).reverse ++ [p]) :=
      pathFrom_append ht hlast hp (adjacent_comm p s ▸ hadj)
    simpa using hrev

theorem reachable_trans {cells : List Cell} {p q r : Cell}
    (h₁ : Reachable cells p q) (h₂ : Reachable cells q r) : Reachable cells p r := by
  induction h₂ with
  | refl => exact h₁
  | @step q r h hq hr ha ih => exact Reachable.step ih hq hr ha

theorem pathFrom_to_reachable {cells : List Cell} {p : Cell} :
    ∀ {path : List Cell}, PathFrom cells p path →
      ∀ q, path.getLast? = some q → Reachable cells p q := by
  intro path h
  induction h with
  | @single p hp => intro q he; simp only [List.getLast?_singleton, Option.some.injEq] at he; subst q; exact Reachable.refl
  | @cons p s path hp hadj hs h ih =>
    intro q he
    have ht : Reachable cells p s := Reachable.step Reachable.refl hp hs hadj
    exact reachable_trans ht (ih q he)

theorem reachable_symm {cells : List Cell} {p q : Cell}
    (hp : p ∈ cells) (h : Reachable cells p q) : Reachable cells q p := by
  rcases reachable_to_pathFrom hp h with ⟨path, hpath, hend⟩
  exact pathFrom_to_reachable (pathFrom_reverse hpath hend) p (by simpa using pathFrom_head hpath)

theorem boardConnected_sound {cells : List Cell} (hc : cells ≠ [])
    (h : boardConnected cells = true) : BoardConnected cells := by
  cases cells with
  | nil => contradiction
  | cons p rest =>
    intro a ha b hb
    simp only [boardConnected, List.all_eq_true, List.contains_iff_mem] at h
    have hbase : ∀ x ∈ [p], x ∈ p :: rest ∧ Reachable (p :: rest) p x := by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst x
      exact ⟨by simp, Reachable.refl⟩
    have hr_a := connectedFuel_sound (cells := p :: rest) (p := p)
      (p :: rest).length [p] hbase a (h a ha)
    have hr_b := connectedFuel_sound (cells := p :: rest) (p := p)
      (p :: rest).length [p] hbase b (h b hb)
    have hpa : Reachable (p :: rest) a p := reachable_symm (by simp) hr_a.2
    have hab : Reachable (p :: rest) a b := reachable_trans hpa hr_b.2
    rcases reachable_to_pathFrom ha hab with ⟨path, hp, hend⟩
    exact ⟨path, pathFrom_head hp, hend, pathFrom_mem hp, pathFrom_path hp⟩

/-- Every accepted spanning step extends paths from the original root. -/
theorem checkSpanningSteps_sound {cells : List Cell} {root : Cell} :
    ∀ (steps : List (Cell × Cell)) (reached : List Cell),
      (∀ q ∈ reached, q ∈ cells ∧ Reachable cells root q) →
      ∀ q ∈ checkSpanningSteps cells reached steps,
        q ∈ cells ∧ Reachable cells root q := by
  intro steps
  induction steps with
  | nil => intro reached h; exact h
  | cons e steps ih =>
    rcases e with ⟨u, v⟩
    intro reached h
    simp only [checkSpanningSteps]
    split
    · rename_i hstep
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hstep
      apply ih
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hstep.1.2,
          Reachable.step (h u hstep.1.1).2 (h u hstep.1.1).1 hstep.1.2 hstep.2⟩
      · exact h q hq
    · exact h

 theorem boardConnectedBySteps_sound {cells : List Cell} {root : Cell}
    {steps : List (Cell × Cell)}
    (h : boardConnectedBySteps cells root steps = true) : BoardConnected cells := by
  simp only [boardConnectedBySteps, Bool.and_eq_true,
    List.contains_iff_mem, List.all_eq_true] at h
  have hbase : ∀ q ∈ [root], q ∈ cells ∧ Reachable cells root q := by
    intro q hq
    have heq : q = root := List.mem_singleton.mp hq
    subst q
    exact ⟨h.1, Reachable.refl⟩
  have reached := checkSpanningSteps_sound steps [root] hbase
  intro p hp q hq
  have hp' := (reached p (h.2 p hp)).2
  have hq' := (reached q (h.2 q hq)).2
  have hpq := reachable_trans (reachable_symm h.1 hp') hq'
  obtain ⟨path, hpath, hlast⟩ := reachable_to_pathFrom hp hpq
  exact ⟨path, pathFrom_head hpath, hlast, pathFrom_mem hpath, pathFrom_path hpath⟩

 theorem kotani_connected : BoardConnected kotaniCells :=
  boardConnectedBySteps_sound kotani_spanning_computation

 theorem kotani_witness :
    kotaniCells.length = 34 ∧ BoardConnected kotaniCells ∧ TilingCount kotaniCells = 2000 :=
  ⟨kotani_area, kotani_connected, kotani_T_eq_2000⟩

end Domino32
