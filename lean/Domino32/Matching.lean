import Domino32.Basic

namespace Domino32

universe u

theorem nodup_map_of_injective {α β : Type u} {f : α → β} {l : List α}
    (hinj : ∀ a b, f a = f b → a = b) (h : l.Nodup) : (l.map f).Nodup := by
  exact List.pairwise_map.mpr <| h.imp (fun hn heq => hn (hinj _ _ heq))

theorem tilingCells_cons (d : Cell × Cell) (m : Tiling) :
    tilingCells (d :: m) = d.1 :: d.2 :: tilingCells m := rfl

theorem tilingCells_eq_nil {m : Tiling} (h : tilingCells m = []) : m = [] := by
  cases m with
  | nil => rfl
  | cons d ds => rw [tilingCells_cons] at h; contradiction

theorem mem_tilingCells {d : Cell × Cell} {m : Tiling} {x : Cell}
    (hd : d ∈ m) (hx : x ∈ dominoCells d) : x ∈ tilingCells m :=
  List.mem_flatMap.mpr ⟨d, hd, hx⟩

theorem tilingCells_cons_nodup {d : Cell × Cell} {m : Tiling}
    (h : (tilingCells (d :: m)).Nodup) :
    d.1 ≠ d.2 ∧ d.1 ∉ tilingCells m ∧ d.2 ∉ tilingCells m ∧ (tilingCells m).Nodup := by
  rw [tilingCells_cons] at h
  rcases List.nodup_cons.mp h with ⟨hp, hrest⟩
  rcases List.nodup_cons.mp hrest with ⟨hq, hm⟩
  exact ⟨by intro heq; exact hp (by simp [heq]),
    by intro hin; exact hp (by simp [hin]), hq, hm⟩

theorem tilingCells_cons_nodup_of {d : Cell × Cell} {m : Tiling}
    (hne : d.1 ≠ d.2) (h1 : d.1 ∉ tilingCells m) (h2 : d.2 ∉ tilingCells m)
    (hn : (tilingCells m).Nodup) : (tilingCells (d :: m)).Nodup := by
  rw [tilingCells_cons]
  exact List.nodup_cons.mpr ⟨by simp [hne, h1], List.nodup_cons.mpr ⟨h2, hn⟩⟩

theorem perm_remove {a : Cell} {s t : List Cell} (h : (a :: s).Perm t) : s.Perm (t.erase a) :=
  List.cons_perm_iff_perm_erase.mp h |>.2

theorem perm_remove_two {a b : Cell} {s t : List Cell}
    (h : (a :: b :: s).Perm t) : s.Perm ((t.erase a).erase b) :=
  perm_remove (perm_remove h)

theorem remove_head_erase (p q : Cell) (rest : List Cell) :
    ((p :: rest).erase p).erase q = rest.erase q := by rw [List.erase_cons_head]

theorem head_lt_of_sorted {p : Cell} {rest : List Cell}
    (hs : (p :: rest).Pairwise (fun a b => cellLt a b = true))
    {q : Cell} (hq : q ∈ rest) : cellLt p q = true :=
  (List.pairwise_cons.mp hs).1 q hq

theorem matching_remove_cons {p q : Cell} {rest : List Cell} {m : Tiling}
    (hm : CanonicalMatching (p :: rest) ((p,q) :: m)) :
    CanonicalMatching (rest.erase q) m := by
  have hn := tilingCells_cons_nodup (d := (p,q)) (m := m) hm.disjoint
  have hp_not : p ∉ tilingCells m := hn.2.1
  have hq_not : q ∉ tilingCells m := hn.2.2.1
  have htailperm : (tilingCells m).Perm (rest.erase q) := by
    have hh : (p :: q :: tilingCells m).Perm (p :: rest) := by
      change (tilingCells ((p,q) :: m)).Perm (p :: rest)
      exact hm.covers
    have hh2 := perm_remove_two hh
    simpa only [remove_head_erase] using hh2
  refine ⟨?_, hm.nodup.tail, hn.2.2.2, htailperm, hm.sorted.tail⟩
  intro e he
  have he' := hm.valid e (by simp [he])
  have hemem1 : e.1 ∈ tilingCells m := mem_tilingCells he (by simp [dominoCells])
  have hemem2 : e.2 ∈ tilingCells m := mem_tilingCells he (by simp [dominoCells])
  have hne1 : e.1 ≠ p := by intro h; exact hp_not (h ▸ hemem1)
  have hne2 : e.2 ≠ p := by intro h; exact hp_not (h ▸ hemem2)
  have hneq1 : e.1 ≠ q := by intro h; exact hq_not (h ▸ hemem1)
  have hneq2 : e.2 ≠ q := by intro h; exact hq_not (h ▸ hemem2)
  have hp1 := List.mem_cons.mp he'.1.1
  have hp2 := List.mem_cons.mp he'.1.2.1
  refine ⟨⟨?_, ?_, he'.1.2.2⟩, he'.2⟩
  · exact (List.mem_erase_of_ne hneq1).mpr (hp1.resolve_left hne1)
  · exact (List.mem_erase_of_ne hneq2).mpr (hp2.resolve_left hne2)

theorem matching_cons {p q : Cell} {rest : List Cell} {m : Tiling}
    (hs : (p :: rest).Pairwise (fun a b => cellLt a b = true))
    (hq : q ∈ rest) (hadj : adjacent p q = true)
    (hm : CanonicalMatching (rest.erase q) m) :
    CanonicalMatching (p :: rest) ((p,q) :: m) := by
  have hpq : cellLt p q = true := head_lt_of_sorted hs hq
  have hpne : p ∉ rest := (List.nodup_cons.mp (hs.imp (fun h => cellLt_ne h))).1
  have hqne : q ∉ rest.erase q := (List.Nodup.not_mem_erase (hs.tail.imp (fun h => cellLt_ne h)))
  have hpne' : p ∉ rest.erase q := by
    intro h; exact hpne (List.mem_of_mem_erase h)
  have hp_not : p ∉ tilingCells m := by
    intro h; exact hpne' (hm.covers.mem_iff.mp h)
  have hq_not : q ∉ tilingCells m := by
    intro h; exact hqne (hm.covers.mem_iff.mp h)
  have hpqne : p ≠ q := cellLt_ne hpq
  have htailvalid : ∀ e ∈ m, e.1 ∈ p :: rest ∧ e.2 ∈ p :: rest := by
    intro e he
    have hv := hm.valid e he
    exact ⟨List.mem_cons_of_mem p (List.mem_of_mem_erase hv.1.1),
      List.mem_cons_of_mem p (List.mem_of_mem_erase hv.1.2.1)⟩
  have hnodup : (p,q) ∉ m := by
    intro h
    have hp_old := (hm.valid (p,q) h).1.1
    exact hpne' hp_old
  refine ⟨?_, List.nodup_cons.mpr ⟨hnodup, hm.nodup⟩,
    tilingCells_cons_nodup_of hpqne hp_not hq_not hm.disjoint, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨by simp, List.mem_cons_of_mem p hq, hadj⟩, cellLt_le hpq⟩
    · exact ⟨⟨(htailvalid e he).1, (htailvalid e he).2, (hm.valid e he).1.2.2⟩,
        (hm.valid e he).2⟩
  · have htail := hm.covers
    have hr : rest.Perm (q :: rest.erase q) := List.perm_cons_erase hq
    have h1 : (p :: q :: tilingCells m).Perm (p :: q :: rest.erase q) :=
      (List.Perm.cons p (List.Perm.cons q htail))
    have h2 : (p :: q :: rest.erase q).Perm (p :: rest) :=
      List.Perm.cons p hr.symm
    exact h1.trans h2
  · apply List.pairwise_cons.mpr
    refine ⟨?_, hm.sorted⟩
    intro e he
    have he1 := (htailvalid e he).1
    have hne : e.1 ≠ p := by
      intro h
      have hp_in := hm.valid e he |>.1.1
      exact hpne' (h ▸ hp_in)
    exact head_lt_of_sorted hs ((List.mem_cons.mp he1).resolve_left hne)


theorem cellLt_trans {p q r : Cell} (hpq : cellLt p q = true) (hqr : cellLt q r = true) :
    cellLt p r = true := by
  simp only [cellLt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Cell.row, Cell.col] at hpq hqr ⊢
  omega

theorem pairwise_head_lt {α : Type} {R : α → α → Prop}
    (htrans : ∀ {a b c}, R a b → R b c → R a c)
    {a b : α} {l : List α} (hs : (a :: l).Pairwise R) (hb : b ∈ l) : R a b := by
  induction l generalizing a with
  | nil => simp at hb
  | cons c cs ih =>
    have hh := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hh.1 b (by simp)
    · exact htrans (hh.1 c (by simp)) (ih hh.2 hb)

theorem first_le_of_canonical {p : Cell} {rest : List Cell} {m : Tiling}
    (hs : (p :: rest).Pairwise (fun a b => cellLt a b = true))
    (hm : CanonicalMatching (p :: rest) m)
    {d : Cell × Cell} (hd : d ∈ m) : cellLe p d.1 = true := by
  cases m with
  | nil => simp at hd
  | cons e es =>
    have hv := hm.valid e (by simp)
    have he : cellLe p e.1 = true := by
      rcases List.mem_cons.mp hv.1.1 with heq | hp
      · rw [← heq]; exact cellLe_refl _
      · exact cellLt_le (head_lt_of_sorted hs hp)
    rcases List.mem_cons.mp hd with rfl | hd
    · exact he
    · have hed : cellLt e.1 d.1 = true := pairwise_head_lt
        (R := fun a b : Cell × Cell => cellLt a.1 b.1 = true)
        (fun h1 h2 => cellLt_trans h1 h2) hm.sorted hd
      exact cellLe_trans he (cellLt_le hed)


theorem find_first_domino {p : Cell} {rest : List Cell} {m : Tiling}
    (hs : (p :: rest).Pairwise (fun a b => cellLt a b = true))
    (hm : CanonicalMatching (p :: rest) m) :
    ∃ q, (p,q) ∈ m ∧ q ∈ rest ∧ adjacent p q = true ∧ cellLe p q = true := by
  have hp : p ∈ p :: rest := by simp
  have hpt : p ∈ tilingCells m := hm.covers.mem_iff.mpr hp
  obtain ⟨d, hd, hpd⟩ := List.mem_flatMap.mp hpt
  have hv := hm.valid d hd
  have hpd' : p = d.1 ∨ p = d.2 := by simpa [dominoCells] using hpd
  rcases hpd' with hpfirst | hpsecond
  · have hdq : d.2 ∈ rest := by
      rcases List.mem_cons.mp hv.1.2.1 with heq | hrest
      · exfalso
        have hself : d.1 = d.2 := hpfirst.symm.trans heq.symm
        exact adjacent_ne hv.1.2.2 hself
      · exact hrest
    have heq : d = (p, d.2) := Prod.ext hpfirst.symm rfl
    rw [heq] at hd hv
    exact ⟨d.2, hd, hdq, hv.1.2.2, hv.2⟩
  · exfalso
    have hle := first_le_of_canonical hs hm hd
    have hge : cellLe d.1 p = true := by
      rw [hpsecond]
      exact hv.2
    have heq : p = d.1 := cellLe_antisymm hle hge
    have hself : d.1 = d.2 := heq.symm.trans hpsecond
    exact adjacent_ne hv.1.2.2 hself

theorem matching_move_head {p q : Cell} {rest : List Cell} {m : Tiling}
    (hs : (p :: rest).Pairwise (fun a b => cellLt a b = true))
    (hm : CanonicalMatching (p :: rest) m) (hd : (p,q) ∈ m) :
    ∃ n, m = (p,q) :: n := by
  induction m with
  | nil => simp at hd
  | cons d ds ih =>
    rcases List.mem_cons.mp hd with heq | hd
    · rw [heq]; exact ⟨ds, rfl⟩
    · exfalso
      have hv := hm.valid d (by simp)
      have hle : cellLe p d.1 = true := by
        rcases List.mem_cons.mp hv.1.1 with heq | hp
        · rw [← heq]; exact cellLe_refl _
        · exact cellLt_le (head_lt_of_sorted hs hp)
      have hlt : cellLt d.1 p = true := pairwise_head_lt
        (R := fun a b : Cell × Cell => cellLt a.1 b.1 = true)
        (fun h1 h2 => cellLt_trans h1 h2) hm.sorted hd
      have heq : d.1 = p := cellLe_antisymm (cellLt_le hlt) hle
      exact cellLt_ne hlt heq


theorem matchingEnum_sound {cells : List Cell}
    (hs : cells.Pairwise (fun a b => cellLt a b = true))
    {m : Tiling} (hm : m ∈ matchingEnum cells) : CanonicalMatching cells m := by
  induction cells using matchingEnum.induct generalizing m with
  | case1 =>
    rw [matchingEnum.eq_1] at hm
    have hm' : m = [] := by simpa using hm
    subst m
    exact ⟨by simp, by simp, by simp [tilingCells], by simp [tilingCells], by simp⟩
  | case2 p rest ih =>
    rw [matchingEnum.eq_2] at hm
    obtain ⟨q, hq, hmem⟩ := List.mem_flatMap.mp hm
    obtain ⟨m', hm', heq⟩ := List.mem_map.mp hmem
    have hq' := List.mem_filter.mp hq
    subst m
    exact matching_cons hs hq'.1 hq'.2 (ih q (hs.tail.erase q) hm')

theorem matchingEnum_complete {cells : List Cell}
    (hs : cells.Pairwise (fun a b => cellLt a b = true))
    {m : Tiling} (hm : CanonicalMatching cells m) : m ∈ matchingEnum cells := by
  induction cells using matchingEnum.induct generalizing m with
  | case1 =>
    have hm0 : m = [] := tilingCells_eq_nil (List.Perm.eq_nil hm.covers)
    subst m
    rw [matchingEnum.eq_1]
    simp
  | case2 p rest ih =>
    obtain ⟨q, hd, hq, hadj, hle⟩ := find_first_domino hs hm
    obtain ⟨n, rfl⟩ := matching_move_head hs hm hd
    rw [matchingEnum.eq_2]
    apply List.mem_flatMap.mpr
    refine ⟨q, List.mem_filter.mpr ⟨hq, hadj⟩, ?_⟩
    apply List.mem_map.mpr
    exact ⟨n, ih q (hs.tail.erase q) (matching_remove_cons hm), rfl⟩

theorem matchingEnum_nodup {cells : List Cell}
    (hs : cells.Pairwise (fun a b => cellLt a b = true)) : (matchingEnum cells).Nodup := by
  induction cells using matchingEnum.induct with
  | case1 => rw [matchingEnum.eq_1]; simp
  | case2 p rest ih =>
    rw [matchingEnum.eq_2]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro q hq
      apply nodup_map_of_injective (fun a b h => by injection h)
      exact ih q (hs.tail.erase q)
    · apply (hs.tail.imp (fun h => cellLt_ne h)).filter _ |>.imp
      intro hq1 hq2 hne x hx y hy heq
      obtain ⟨m, hm, hxe⟩ := List.mem_map.mp hx
      obtain ⟨n, hn, hye⟩ := List.mem_map.mp hy
      rw [← hxe, ← hye] at heq
      injection heq with hp hn
      exact hne (by injection hp)

theorem matchingEnum_spec {cells : List Cell}
    (hs : cells.Pairwise (fun a b => cellLt a b = true)) :
    (matchingEnum cells).Nodup ∧ ∀ m, m ∈ matchingEnum cells ↔ CanonicalMatching cells m :=
  ⟨matchingEnum_nodup hs, fun m => ⟨matchingEnum_sound hs, matchingEnum_complete hs⟩⟩

end Domino32
