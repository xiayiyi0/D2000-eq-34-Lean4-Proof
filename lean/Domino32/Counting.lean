import Domino32.Matching

namespace Domino32

/-- The enumerated matchings whose first domino pairs `p` with `q`. -/
def firstFiber (p : Cell) (rest : List Cell) (q : Cell) : List Tiling :=
  (matchingEnum (rest.erase q)).map (fun m => (p, q) :: m)

 theorem tilingCount_nil : TilingCount [] = 1 := by
  rw [TilingCount, matchingEnum.eq_1]
  rfl

 theorem matchingEnum_cons_eq_flatMap (p : Cell) (rest : List Cell) :
    matchingEnum (p :: rest) =
      (rest.filter (fun q => adjacent p q)).flatMap (firstFiber p rest) :=
  matchingEnum.eq_2 p rest

@[simp] theorem firstFiber_length (p : Cell) (rest : List Cell) (q : Cell) :
    (firstFiber p rest q).length = TilingCount (rest.erase q) := by
  simp only [firstFiber, List.length_map, TilingCount]



theorem cell_eq_right {p q : Cell} (h : p.1 = q.1) (hc : p.2 = q.2+1) (hlt : p.2 < q.2) :
    q = (p.1, p.2+1) := by
  cases p with
  | mk pr pc =>
    cases q with
    | mk qr qc =>
      simp only at h hc hlt
      have heq : qc = pc + 1 := by omega
      simp [h, heq]

theorem cell_eq_right' {p q : Cell} (h : p.1 = q.1) (hc : q.2 = p.2+1) :
    q = (p.1, p.2+1) := by
  cases p with
  | mk pr pc =>
    cases q with
    | mk qr qc =>
      simp only at h hc
      simp [h, hc]

theorem cell_eq_down {p q : Cell} (h : q.1 = p.1+1) (hc : p.2 = q.2) :
    q = (p.1+1, p.2) := by
  cases p with
  | mk pr pc =>
    cases q with
    | mk qr qc =>
      simp only at h hc
      simp [h, hc]

theorem forced_domino_unique {p q : Cell} {rest : List Cell}
    (hs : (p::rest).Pairwise (fun a b => cellLt a b = true))
    (hq : q ∈ rest) (hadj : adjacent p q = true) :
    q = (p.1,p.2+1) ∨ q = (p.1+1,p.2) := by
  have hlt := head_lt_of_sorted hs hq
  simp only [adjacent, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Cell.row, Cell.col] at hadj
  simp only [cellLt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Cell.row, Cell.col] at hlt
  rcases hadj with h | h
  · rcases h with ⟨hr,hc⟩
    have hrow : p.fst = q.fst := hr
    have hc' : p.snd = q.snd + 1 ∨ q.snd = p.snd + 1 := hc
    have hlt' : p.2 < q.2 := by
      rcases hlt with hh | hh
      · omega
      · exact hh.2
    rcases hc' with hc | hc
    · exact Or.inl (cell_eq_right hrow hc hlt')
    · exact Or.inl (cell_eq_right' hrow hc)
  · rcases h with ⟨hc,hr⟩
    have hcol : p.snd = q.snd := hc
    have hr' : p.fst = q.fst + 1 ∨ q.fst = p.fst + 1 := hr
    rcases hr' with hr | hr
    · exfalso; omega
    · exact Or.inr (cell_eq_down hr hcol)



theorem unique_neighbor_filter {p q : Cell} {rest : List Cell}
    (hs : (p :: rest).Pairwise (fun a b => cellLt a b = true))
    (hq : q ∈ rest) (hadj : adjacent p q = true)
    (hu : ∀ r ∈ rest, adjacent p r = true → r = q) :
    rest.filter (fun r => adjacent p r) = [q] := by
  induction rest with
  | nil => simp at hq
  | cons r rest ih =>
    simp only [List.mem_cons] at hq
    have hpair := List.pairwise_cons.mp hs
    have hrpair := List.pairwise_cons.mp hpair.2
    have hsr : (p :: rest).Pairwise (fun a b => cellLt a b = true) := by
      have hp' : ∀ x ∈ rest, cellLt p x = true := by
        intro x hx
        exact hpair.1 x (by simp [hx])
      exact List.pairwise_cons.mpr ⟨hp', hrpair.2⟩
    by_cases hr : r = q
    · subst r
      have htail : ∀ x ∈ rest, ¬ adjacent p x = true := by
        intro x hx hax
        have hxq := hu x (by simp [hx]) hax
        have hne := hrpair.1 x hx
        exact (cellLt_ne hne) hxq.symm
      have hrest : rest.filter (fun x => adjacent p x) = [] :=
        List.filter_eq_nil_iff.mpr htail
      simp [hadj, hrest]
    · have hqr : q ∈ rest := by
        rcases hq with h | h
        · exact (hr h.symm).elim
        · exact h
      have hnot : ¬ adjacent p r = true := by
        intro hapr
        exact hr (hu r (by simp) hapr)
      rw [List.filter_cons_of_neg hnot]
      exact ih hsr hqr (fun x hx => hu x (by simp [hx]))

theorem tilingCount_unique_neighbor {p q : Cell} {rest : List Cell}
    (hs : (p :: rest).Pairwise (fun a b => cellLt a b = true))
    (hq : q ∈ rest) (hadj : adjacent p q = true)
    (hu : ∀ r ∈ rest, adjacent p r = true → r = q) :
    TilingCount (p :: rest) = TilingCount (rest.erase q) := by
  rw [TilingCount, matchingEnum.eq_2, unique_neighbor_filter hs hq hadj hu]
  simp [TilingCount]




theorem filter_two_neighbors {p a b : Cell} {rest : List Cell}
    (hs : (p :: rest).Pairwise (fun x y => cellLt x y = true))
    (ha : a ∈ rest) (hb : b ∈ rest)
    (haa : adjacent p a = true) (hbb : adjacent p b = true)
    (hne : a ≠ b) (hab : cellLt a b = true)
    (hneigh : ∀ q ∈ rest, adjacent p q = true → q = a ∨ q = b) :
    rest.filter (fun q => adjacent p q) = [a,b] := by
  induction rest with
  | nil => simp at ha
  | cons x rest ih =>
    have hpair := List.pairwise_cons.mp hs
    have hxpair := List.pairwise_cons.mp hpair.2
    have hsr : (p :: rest).Pairwise (fun a b => cellLt a b = true) := by
      apply List.pairwise_cons.mpr
      constructor
      · intro q hq; exact hpair.1 q (by simp [hq])
      · exact hxpair.2
    have hxa : x = a ∨ x = b ∨ (x ≠ a ∧ x ≠ b ∧ adjacent p x = false) := by
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        · right; right
          refine ⟨hxa, hxb, ?_⟩
          apply Bool.eq_false_iff.mpr
          intro hax
          rcases hneigh x (by simp) hax with h | h
          · exact hxa h
          · exact hxb h
    rcases hxa with hxa | hxa
    · subst x
      have hbr : b ∈ rest := by
        rcases List.mem_cons.mp hb with h | h
        · exact (hne h.symm).elim
        · exact h
      have hrest : rest.filter (fun q => adjacent p q) = [b] := by
        apply unique_neighbor_filter hsr hbr hbb
        intro q hq haq
        rcases hneigh q (by simp [hq]) haq with h | h
        · subst q
          have hh := hxpair.1 a hq
          exact (cellLt_ne hh) rfl |>.elim
        · exact h
      simp [haa, hrest]
    · rcases hxa with hxb | hxa
      · subst x
        have har : a ∈ rest := by
          rcases List.mem_cons.mp ha with h | h
          · exact (hne h).elim
          · exact h
        have hlt : cellLt b a = true := head_lt_of_sorted hs.tail har
        have hle := cellLe_antisymm (cellLt_le hlt) (cellLt_le hab)
        exact (hne hle.symm).elim
      · rcases hxa with ⟨hxa, hxb, hax⟩
        rw [List.filter_cons_of_neg (by simp [hax])]
        apply ih hsr
        · exact (List.mem_cons.mp ha).resolve_left (fun h => hxa h.symm)
        · exact (List.mem_cons.mp hb).resolve_left (fun h => hxb h.symm)
        · intro q hq haq; exact hneigh q (by simp [hq]) haq

theorem tilingCount_two_neighbors {p a b : Cell} {rest : List Cell}
    (hs : (p :: rest).Pairwise (fun x y => cellLt x y = true))
    (ha : a ∈ rest) (hb : b ∈ rest)
    (haa : adjacent p a = true) (hbb : adjacent p b = true)
    (hne : a ≠ b) (hab : cellLt a b = true)
    (hneigh : ∀ q ∈ rest, adjacent p q = true → q = a ∨ q = b) :
    TilingCount (p :: rest) =
      TilingCount (rest.erase a) + TilingCount (rest.erase b) := by
  rw [TilingCount, matchingEnum_cons_eq_flatMap,
    filter_two_neighbors hs ha hb haa hbb hne hab hneigh]
  simp [firstFiber_length]



end Domino32
