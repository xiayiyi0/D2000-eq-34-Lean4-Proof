import Domino32.Matching
import Domino32.CellMaps
import Domino32.Connectivity

namespace Domino32

/-! # Sorting cells into canonical lexicographical order -/

def insertCell (p : Cell) : List Cell → List Cell
  | [] => [p]
  | q :: rest => if cellLe p q then p :: q :: rest else q :: insertCell p rest

def sortCells : List Cell → List Cell
  | [] => []
  | p :: rest => insertCell p (sortCells rest)

theorem insertCell_perm (p : Cell) (l : List Cell) : (insertCell p l).Perm (p :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons q rest ih =>
    simp only [insertCell]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons q ih).trans (List.Perm.swap p q rest)

theorem sortCells_perm (l : List Cell) : (sortCells l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons p rest ih =>
    exact (insertCell_perm p (sortCells rest)).trans (List.Perm.cons p ih)

theorem cellLt_of_not_cellLe {p q : Cell} (h : cellLe p q = false) : cellLt q p = true := by
  simp only [cellLe, cellLt, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq,
    beq_eq_false_iff_ne, beq_iff_eq, Cell.row, Cell.col] at h ⊢
  omega

theorem cellLt_of_cellLe_ne {p q : Cell} (hle : cellLe p q = true) (hne : p ≠ q) :
    cellLt p q = true :=
  (cellLt_iff_le_ne p q).mpr ⟨hle, hne⟩

theorem insertCell_sorted {p : Cell} {l : List Cell}
    (hp : p ∉ l) (hs : l.Pairwise (fun a b => cellLt a b = true)) :
    (insertCell p l).Pairwise (fun a b => cellLt a b = true) := by
  induction l with
  | nil => simp [insertCell]
  | cons q rest ih =>
    have hq_ne : p ≠ q := fun heq => hp (by simp [heq])
    have hp_rest : p ∉ rest := fun hm => hp (by simp [hm])
    simp only [insertCell]
    split
    · rename_i hle
      have hlt : cellLt p q = true := cellLt_of_cellLe_ne hle hq_ne
      apply List.pairwise_cons.mpr
      refine ⟨?_, hs⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact cellLt_trans hlt ((List.pairwise_cons.mp hs).1 x hx)
    · rename_i hle
      have hfalse : cellLe p q = false := Bool.eq_false_iff.mpr hle
      have hqp : cellLt q p = true := cellLt_of_not_cellLe hfalse
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih hp_rest (List.pairwise_cons.mp hs).2⟩
      intro x hx
      have hx' : x ∈ p :: rest := (insertCell_perm p rest).mem_iff.mp hx
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact hqp
      · exact (List.pairwise_cons.mp hs).1 x hx'

theorem sortCells_sorted {l : List Cell} (hn : l.Nodup) :
    (sortCells l).Pairwise (fun a b => cellLt a b = true) := by
  induction l with
  | nil => simp [sortCells]
  | cons p rest ih =>
    rcases List.nodup_cons.mp hn with ⟨hp, hnr⟩
    have hp' : p ∉ sortCells rest := fun hm => hp ((sortCells_perm rest).mem_iff.mp hm)
    exact insertCell_sorted hp' (ih hnr)

theorem sortCells_length (l : List Cell) : (sortCells l).length = l.length :=
  (sortCells_perm l).length_eq

theorem sortCells_nodup {l : List Cell} (hn : l.Nodup) : (sortCells l).Nodup :=
  (sortCells_perm l).nodup_iff.mpr hn

/-! # Graph isomorphism invariance of `matchingEnum` and `TilingCount` -/

theorem erase_map_of_injective {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hinj : ∀ a b, f a = f b → a = b) (a : α) (l : List α) :
    (l.map f).erase (f a) = (l.erase a).map f := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases hxa : x = a
    · subst x
      simp
    · have hfx : (f x == f a) = false := by
        apply beq_false_of_ne
        intro heq
        exact hxa (hinj x a heq)
      have hxa' : (x == a) = false := beq_false_of_ne hxa
      simp [hfx, hxa', ih]

theorem matchingEnum_map {f : Cell → Cell}
    (hinj : ∀ a b, f a = f b → a = b)
    (hadj : ∀ a b, adjacent (f a) (f b) = adjacent a b)
    (cells : List Cell) :
    matchingEnum (cells.map f) =
      (matchingEnum cells).map (fun m => m.map (fun d => (f d.1, f d.2))) := by
  induction cells using matchingEnum.induct with
  | case1 =>
    simp only [List.map_nil]
    rw [matchingEnum.eq_1]
    rfl
  | case2 p rest ih =>
    simp only [List.map_cons]
    rw [matchingEnum.eq_2, matchingEnum.eq_2]
    rw [List.filter_map]
    have hcomp : (fun q => adjacent (f p) (f q)) = (fun q => adjacent p q) := by
      funext q; exact hadj p q
    rw [show (fun x => adjacent (f p) x) ∘ f = (fun q => adjacent p q) from hcomp]
    rw [List.flatMap_map, List.map_flatMap]
    congr 1
    funext q
    rw [erase_map_of_injective hinj q rest, ih q]
    simp [List.map_map]

theorem tilingCount_map {f : Cell → Cell}
    (hinj : ∀ a b, f a = f b → a = b)
    (hadj : ∀ a b, adjacent (f a) (f b) = adjacent a b)
    (cells : List Cell) :
    TilingCount (cells.map f) = TilingCount cells := by
  simp [TilingCount, matchingEnum_map hinj hadj]

theorem tilingCount_translate (d : Cell) (cells : List Cell) :
    TilingCount (cells.map (translateCell d)) = TilingCount cells :=
  tilingCount_map (translateCell_injective d) (adjacent_translateCell d) cells

theorem tilingCount_transpose (cells : List Cell) :
    TilingCount (cells.map transposeCell) = TilingCount cells :=
  tilingCount_map transposeCell_injective adjacent_transposeCell cells

/-! # Canonicalization of matchings and permutation invariance of `TilingCount` -/

def canonDomino (d : Cell × Cell) : Cell × Cell :=
  if cellLe d.1 d.2 then d else (d.2, d.1)

def insertDomino (d : Cell × Cell) : Tiling → Tiling
  | [] => [d]
  | e :: rest => if cellLe d.1 e.1 then d :: e :: rest else e :: insertDomino d rest

def canonTiling : Tiling → Tiling
  | [] => []
  | d :: rest => insertDomino (canonDomino d) (canonTiling rest)

theorem canonDomino_le (d : Cell × Cell) :
    cellLe (canonDomino d).1 (canonDomino d).2 = true := by
  unfold canonDomino
  split
  · assumption
  · rename_i h
    have hfalse : cellLe d.1 d.2 = false := Bool.eq_false_iff.mpr h
    exact cellLt_le (cellLt_of_not_cellLe hfalse)

theorem canonDomino_of_le {d : Cell × Cell} (h : cellLe d.1 d.2 = true) :
    canonDomino d = d := by
  simp [canonDomino, h]

theorem canonDomino_dominoIn {cells : List Cell} {d : Cell × Cell} (h : DominoIn cells d) :
    DominoIn cells (canonDomino d) := by
  unfold canonDomino
  split
  · exact h
  · exact ⟨h.2.1, h.1, by rw [adjacent_comm]; exact h.2.2⟩

theorem dominoCells_canonDomino_perm (d : Cell × Cell) :
    (dominoCells (canonDomino d)).Perm (dominoCells d) := by
  unfold canonDomino
  split
  · exact List.Perm.refl _
  · exact List.Perm.swap d.1 d.2 []

theorem insertDomino_perm (d : Cell × Cell) (m : Tiling) :
    (insertDomino d m).Perm (d :: m) := by
  induction m with
  | nil => exact List.Perm.refl _
  | cons e rest ih =>
    simp only [insertDomino]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons e ih).trans (List.Perm.swap d e rest)

theorem canonTiling_perm_map (m : Tiling) :
    (canonTiling m).Perm (m.map canonDomino) := by
  induction m with
  | nil => exact List.Perm.refl _
  | cons d rest ih =>
    exact (insertDomino_perm (canonDomino d) (canonTiling rest)).trans
      (List.Perm.cons (canonDomino d) ih)

theorem tilingCells_perm_of_perm {m₁ m₂ : Tiling} (h : m₁.Perm m₂) :
    (tilingCells m₁).Perm (tilingCells m₂) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons d _ ih =>
    rw [tilingCells_cons, tilingCells_cons]
    exact List.Perm.cons d.1 (List.Perm.cons d.2 ih)
  | swap d e l =>
    rw [tilingCells_cons, tilingCells_cons, tilingCells_cons, tilingCells_cons]
    have h1 : (e.1 :: e.2 :: d.1 :: d.2 :: tilingCells l).Perm
        (e.1 :: d.1 :: e.2 :: d.2 :: tilingCells l) :=
      List.Perm.cons e.1 (List.Perm.swap d.1 e.2 _)
    have h2 : (e.1 :: d.1 :: e.2 :: d.2 :: tilingCells l).Perm
        (d.1 :: e.1 :: e.2 :: d.2 :: tilingCells l) :=
      List.Perm.swap d.1 e.1 _
    have h3 : (d.1 :: e.1 :: e.2 :: d.2 :: tilingCells l).Perm
        (d.1 :: e.1 :: d.2 :: e.2 :: tilingCells l) :=
      List.Perm.cons d.1 (List.Perm.cons e.1 (List.Perm.swap d.2 e.2 _))
    have h4 : (d.1 :: e.1 :: d.2 :: e.2 :: tilingCells l).Perm
        (d.1 :: d.2 :: e.1 :: e.2 :: tilingCells l) :=
      List.Perm.cons d.1 (List.Perm.swap d.2 e.1 _)
    exact h1.trans (h2.trans (h3.trans h4))
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem tilingCells_map_canonDomino_perm (m : Tiling) :
    (tilingCells (m.map canonDomino)).Perm (tilingCells m) := by
  induction m with
  | nil => exact List.Perm.refl _
  | cons d rest ih =>
    simp only [List.map_cons, tilingCells, List.flatMap_cons]
    exact (dominoCells_canonDomino_perm d).append ih

theorem tilingCells_canonTiling_perm (m : Tiling) :
    (tilingCells (canonTiling m)).Perm (tilingCells m) :=
  (tilingCells_perm_of_perm (canonTiling_perm_map m)).trans
    (tilingCells_map_canonDomino_perm m)

theorem insertDomino_sorted {d : Cell × Cell} {m : Tiling}
    (hdisj : ∀ e ∈ m, d.1 ≠ e.1)
    (hs : m.Pairwise (fun a b => cellLt a.1 b.1 = true)) :
    (insertDomino d m).Pairwise (fun a b => cellLt a.1 b.1 = true) := by
  induction m with
  | nil => simp [insertDomino]
  | cons e rest ih =>
    have hne : d.1 ≠ e.1 := hdisj e (by simp)
    have hdisj_rest : ∀ x ∈ rest, d.1 ≠ x.1 := fun x hx => hdisj x (by simp [hx])
    simp only [insertDomino]
    split
    · rename_i hle
      have hlt : cellLt d.1 e.1 = true := cellLt_of_cellLe_ne hle hne
      apply List.pairwise_cons.mpr
      refine ⟨?_, hs⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact cellLt_trans hlt ((List.pairwise_cons.mp hs).1 x hx)
    · rename_i hle
      have hfalse : cellLe d.1 e.1 = false := Bool.eq_false_iff.mpr hle
      have hed : cellLt e.1 d.1 = true := cellLt_of_not_cellLe hfalse
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih hdisj_rest (List.pairwise_cons.mp hs).2⟩
      intro x hx
      have hx' : x ∈ d :: rest := (insertDomino_perm d rest).mem_iff.mp hx
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact hed
      · exact (List.pairwise_cons.mp hs).1 x hx'

theorem canonTiling_sorted {m : Tiling} (hdisj : (tilingCells m).Nodup) :
    (canonTiling m).Pairwise (fun a b => cellLt a.1 b.1 = true) := by
  induction m with
  | nil => simp [canonTiling]
  | cons d rest ih =>
    have hn := tilingCells_cons_nodup hdisj
    have ihs := ih hn.2.2.2
    simp only [canonTiling]
    apply insertDomino_sorted _ ihs
    intro e he
    have he_mem : e.1 ∈ tilingCells (canonTiling rest) :=
      mem_tilingCells he (by simp [dominoCells])
    have he_rest : e.1 ∈ tilingCells rest :=
      (tilingCells_canonTiling_perm rest).mem_iff.mp he_mem
    have hd_mem : (canonDomino d).1 ∈ dominoCells d := by
      have h1 : (canonDomino d).1 ∈ dominoCells (canonDomino d) := by simp [dominoCells]
      exact (dominoCells_canonDomino_perm d).mem_iff.mp h1
    intro heq
    rw [heq] at hd_mem
    rcases (by simpa [dominoCells] using hd_mem : e.1 = d.1 ∨ e.1 = d.2) with h1 | h2
    · exact hn.2.1 (h1 ▸ he_rest)
    · exact hn.2.2.1 (h2 ▸ he_rest)

theorem insertDomino_erase_self {d : Cell × Cell} {m : Tiling} (hd : d ∉ m) :
    (insertDomino d m).erase d = m := by
  induction m with
  | nil => simp [insertDomino]
  | cons e rest ih =>
    have hed : e ≠ d := fun h => hd (by simp [h])
    have hnot : d ∉ rest := fun h => hd (by simp [h])
    simp only [insertDomino]
    split
    · simp
    · rw [List.erase_cons_tail (by simp [hed])]
      rw [ih hnot]

theorem insertDomino_erase_eq {d : Cell × Cell} {m : Tiling}
    (hs : m.Pairwise (fun a b => cellLt a.1 b.1 = true)) (hd : d ∈ m) :
    insertDomino d (m.erase d) = m := by
  induction m with
  | nil => simp at hd
  | cons e rest ih =>
    rcases List.mem_cons.mp hd with rfl | hd_rest
    · rw [List.erase_cons_head]
      cases rest with
      | nil => rfl
      | cons x xs =>
        have hlt : cellLt d.1 x.1 = true := (List.pairwise_cons.mp hs).1 x (by simp)
        simp [insertDomino, cellLt_le hlt]
    · have hlt : cellLt e.1 d.1 = true := (List.pairwise_cons.mp hs).1 d hd_rest
      have hne : e ≠ d := fun heq => cellLt_ne hlt (congrArg Prod.fst heq)
      have hnotle : cellLe d.1 e.1 = false := by
        cases h : cellLe d.1 e.1 with
        | false => rfl
        | true =>
          exact absurd (cellLe_antisymm (cellLt_le hlt) h) (cellLt_ne hlt)
      rw [List.erase_cons_tail (by simp [hne])]
      simp only [insertDomino, hnotle, Bool.false_eq_true, ↓reduceIte]
      rw [ih (List.pairwise_cons.mp hs).2 hd_rest]

theorem matchingEnum_nodup_of_nodup {cells : List Cell} (hn : cells.Nodup) :
    (matchingEnum cells).Nodup := by
  induction cells using matchingEnum.induct with
  | case1 => rw [matchingEnum.eq_1]; simp
  | case2 p rest ih =>
    rcases List.nodup_cons.mp hn with ⟨_, hnr⟩
    rw [matchingEnum.eq_2]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro q _
      apply nodup_map_of_injective (fun a b h => by injection h)
      exact ih q (hnr.erase q)
    · apply (hnr.filter _).imp
      intro q₁ q₂ hne x hx y hy heq
      obtain ⟨m, _, hxe⟩ := List.mem_map.mp hx
      obtain ⟨n, _, hye⟩ := List.mem_map.mp hy
      rw [← hxe, ← hye] at heq
      injection heq with hp _
      exact hne (by injection hp)

theorem matchingEnum_valid_of_nodup {cells : List Cell} (hn : cells.Nodup)
    {m : Tiling} (hm : m ∈ matchingEnum cells) :
    (∀ d ∈ m, DominoIn cells d) ∧ (tilingCells m).Nodup ∧ (tilingCells m).Perm cells := by
  induction cells using matchingEnum.induct generalizing m with
  | case1 =>
    rw [matchingEnum.eq_1] at hm
    have hm0 : m = [] := by simpa using hm
    subst m
    exact ⟨by simp, by simp [tilingCells], by simp [tilingCells]⟩
  | case2 p rest ih =>
    rcases List.nodup_cons.mp hn with ⟨hp_not, hnr⟩
    rw [matchingEnum.eq_2] at hm
    obtain ⟨q, hq, hmem⟩ := List.mem_flatMap.mp hm
    obtain ⟨n, hn_mem, rfl⟩ := List.mem_map.mp hmem
    rcases List.mem_filter.mp hq with ⟨hq_rest, hadj⟩
    have ⟨hvalid, hdisj, hperm⟩ := ih q (hnr.erase q) hn_mem
    have hp_not_n : p ∉ tilingCells n := fun hm =>
      hp_not (List.mem_of_mem_erase (hperm.mem_iff.mp hm))
    have hq_not_n : q ∉ tilingCells n := fun hm =>
      (List.Nodup.not_mem_erase hnr) (hperm.mem_iff.mp hm)
    refine ⟨?_, tilingCells_cons_nodup_of (adjacent_ne hadj) hp_not_n hq_not_n hdisj, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨by simp, List.mem_cons_of_mem p hq_rest, hadj⟩
      · have hv := hvalid d hd
        exact ⟨List.mem_cons_of_mem p (List.mem_of_mem_erase hv.1),
               List.mem_cons_of_mem p (List.mem_of_mem_erase hv.2.1), hv.2.2⟩
    · rw [tilingCells_cons]
      exact (List.Perm.cons p (List.Perm.cons q hperm)).trans
        (List.Perm.cons p (List.perm_cons_erase hq_rest).symm)

theorem canonTiling_canonical_of_mem {cells : List Cell} (hn : cells.Nodup)
    {m : Tiling} (hm : m ∈ matchingEnum cells) :
    CanonicalMatching cells (canonTiling m) := by
  have ⟨hvalid, hdisj, hperm⟩ := matchingEnum_valid_of_nodup hn hm
  have hsorted : (canonTiling m).Pairwise (fun a b => cellLt a.1 b.1 = true) :=
    canonTiling_sorted hdisj
  have hnodup : (canonTiling m).Nodup :=
    hsorted.imp (fun h heq => cellLt_ne h (congrArg Prod.fst heq))
  have hdisj' : (tilingCells (canonTiling m)).Nodup :=
    (tilingCells_canonTiling_perm m).nodup_iff.mpr hdisj
  have hcovers' : (tilingCells (canonTiling m)).Perm cells :=
    (tilingCells_canonTiling_perm m).trans hperm
  refine ⟨?_, hnodup, hdisj', hcovers', hsorted⟩
  intro d hd
  have hd_map : d ∈ m.map canonDomino := (canonTiling_perm_map m).mem_iff.mp hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd_map
  exact ⟨canonDomino_dominoIn (hvalid e he), canonDomino_le e⟩

theorem canonDomino_eq_endpoints {a b c d : Cell}
    (heq : canonDomino (a, b) = canonDomino (c, d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold canonDomino at heq
  split at heq <;> split at heq
  · injection heq with h1 h2; exact Or.inl ⟨h1, h2⟩
  · injection heq with h1 h2; exact Or.inr ⟨h1, h2⟩
  · injection heq with h1 h2; exact Or.inr ⟨h2, h1⟩
  · injection heq with h1 h2; exact Or.inl ⟨h2, h1⟩

theorem canonTiling_inj_on_matchingEnum {cells : List Cell} (hn : cells.Nodup)
    {m₁ m₂ : Tiling} (h1 : m₁ ∈ matchingEnum cells) (h2 : m₂ ∈ matchingEnum cells)
    (heq : canonTiling m₁ = canonTiling m₂) : m₁ = m₂ := by
  induction cells using matchingEnum.induct generalizing m₁ m₂ with
  | case1 =>
    rw [matchingEnum.eq_1] at h1 h2
    have hm1 : m₁ = [] := by simpa using h1
    have hm2 : m₂ = [] := by simpa using h2
    rw [hm1, hm2]
  | case2 p rest ih =>
    rcases List.nodup_cons.mp hn with ⟨hp_not, hnr⟩
    rw [matchingEnum.eq_2] at h1 h2
    obtain ⟨q₁, hq₁, hmem₁⟩ := List.mem_flatMap.mp h1
    obtain ⟨n₁, hn₁, rfl⟩ := List.mem_map.mp hmem₁
    obtain ⟨q₂, hq₂, hmem₂⟩ := List.mem_flatMap.mp h2
    obtain ⟨n₂, hn₂, rfl⟩ := List.mem_map.mp hmem₂
    have hadj₂ := (List.mem_filter.mp hq₂).2
    have hvalid₁ := matchingEnum_valid_of_nodup (hnr.erase q₁) hn₁
    have hvalid₂ := matchingEnum_valid_of_nodup (hnr.erase q₂) hn₂
    -- `canonDomino (p, q₁)` is in `canonTiling ((p, q₁) :: n₁) = canonTiling ((p, q₂) :: n₂)`
    have hd_in₁ : canonDomino (p, q₁) ∈ canonTiling ((p, q₁) :: n₁) :=
      (canonTiling_perm_map ((p, q₁) :: n₁)).mem_iff.mpr (by simp)
    rw [heq] at hd_in₁
    have hd_in₂ : canonDomino (p, q₁) ∈ ((p, q₂) :: n₂).map canonDomino :=
      (canonTiling_perm_map ((p, q₂) :: n₂)).mem_iff.mp hd_in₁
    obtain ⟨e, he_in, he_eq⟩ := List.mem_map.mp hd_in₂
    have hq_eq : q₁ = q₂ := by
      rcases List.mem_cons.mp he_in with rfl | he_n₂
      · rcases canonDomino_eq_endpoints he_eq.symm with ⟨_, hq⟩ | ⟨hpq, _⟩
        · exact hq
        · exact absurd hpq (adjacent_ne hadj₂)
      · exfalso
        have hp_mem_e : p ∈ dominoCells e := by
          rcases canonDomino_eq_endpoints he_eq.symm with ⟨h1, _⟩ | ⟨h1, _⟩
          · simp [dominoCells, h1]
          · simp [dominoCells, h1]
        have hp_n₂ : p ∈ tilingCells n₂ := mem_tilingCells he_n₂ hp_mem_e
        exact hp_not (List.mem_of_mem_erase (hvalid₂.2.2.mem_iff.mp hp_n₂))
    subst q₂
    have hd_not_n₁ : canonDomino (p, q₁) ∉ canonTiling n₁ := by
      intro hm
      have hmem_t : p ∈ tilingCells (canonTiling n₁) := by
        have hp_cd : p ∈ dominoCells (canonDomino (p, q₁)) :=
          (dominoCells_canonDomino_perm (p, q₁)).mem_iff.mpr (by simp [dominoCells])
        exact mem_tilingCells hm hp_cd
      exact hp_not (List.mem_of_mem_erase
        (hvalid₁.2.2.mem_iff.mp ((tilingCells_canonTiling_perm n₁).mem_iff.mp hmem_t)))
    have hd_not_n₂ : canonDomino (p, q₁) ∉ canonTiling n₂ := by
      intro hm
      have hmem_t : p ∈ tilingCells (canonTiling n₂) := by
        have hp_cd : p ∈ dominoCells (canonDomino (p, q₁)) :=
          (dominoCells_canonDomino_perm (p, q₁)).mem_iff.mpr (by simp [dominoCells])
        exact mem_tilingCells hm hp_cd
      exact hp_not (List.mem_of_mem_erase
        (hvalid₂.2.2.mem_iff.mp ((tilingCells_canonTiling_perm n₂).mem_iff.mp hmem_t)))
    simp only [canonTiling] at heq
    have heq' : (insertDomino (canonDomino (p, q₁)) (canonTiling n₁)).erase (canonDomino (p, q₁)) =
        (insertDomino (canonDomino (p, q₁)) (canonTiling n₂)).erase (canonDomino (p, q₁)) :=
      congrArg (fun l => l.erase (canonDomino (p, q₁))) heq
    rw [insertDomino_erase_self hd_not_n₁, insertDomino_erase_self hd_not_n₂] at heq'
    have hn_eq : n₁ = n₂ := ih q₁ (hnr.erase q₁) hn₁ hn₂ heq'
    rw [hn_eq]

theorem canonicalMatching_erase {p q : Cell} {rest : List Cell} {d : Cell × Cell} {cm : Tiling}
    (hcm : CanonicalMatching (p :: rest) cm) (hd : d ∈ cm)
    (hd_eq : d = canonDomino (p, q)) :
    CanonicalMatching (rest.erase q) (cm.erase d) := by
  have hperm_d : cm.Perm (d :: cm.erase d) := List.perm_cons_erase hd
  have htc_perm : (tilingCells cm).Perm (p :: q :: tilingCells (cm.erase d)) := by
    have h1 := tilingCells_perm_of_perm hperm_d
    rw [tilingCells_cons] at h1
    have h2 : (dominoCells d).Perm [p, q] := by
      rw [hd_eq]; exact dominoCells_canonDomino_perm (p, q)
    exact h1.trans (h2.append (List.Perm.refl _))
  have hdisj_all : (p :: q :: tilingCells (cm.erase d)).Nodup :=
    htc_perm.nodup_iff.mp hcm.disjoint
  rcases List.nodup_cons.mp hdisj_all with ⟨hp_rest_n, hq_all⟩
  rcases List.nodup_cons.mp hq_all with ⟨hq_not_n, hdisj'⟩
  have hp_not_n : p ∉ tilingCells (cm.erase d) := fun hm => hp_rest_n (by simp [hm])
  have hcovers' : (tilingCells (cm.erase d)).Perm (rest.erase q) := by
    have h1 : (p :: q :: tilingCells (cm.erase d)).Perm (p :: rest) :=
      htc_perm.symm.trans hcm.covers
    have h2 := perm_remove_two h1
    simpa only [remove_head_erase] using h2
  refine ⟨?_, hcm.nodup.erase d, hdisj', hcovers', hcm.sorted.erase d⟩
  intro e he
  have he_cm : e ∈ cm := List.mem_of_mem_erase he
  have hv := hcm.valid e he_cm
  have he1_in : e.1 ∈ tilingCells (cm.erase d) := mem_tilingCells he (by simp [dominoCells])
  have he2_in : e.2 ∈ tilingCells (cm.erase d) := mem_tilingCells he (by simp [dominoCells])
  have hne_p1 : e.1 ≠ p := fun h => hp_not_n (h ▸ he1_in)
  have hne_p2 : e.2 ≠ p := fun h => hp_not_n (h ▸ he2_in)
  have hne_q1 : e.1 ≠ q := fun h => hq_not_n (h ▸ he1_in)
  have hne_q2 : e.2 ≠ q := fun h => hq_not_n (h ▸ he2_in)
  refine ⟨⟨?_, ?_, hv.1.2.2⟩, hv.2⟩
  · exact (List.mem_erase_of_ne hne_q1).mpr ((List.mem_cons.mp hv.1.1).resolve_left hne_p1)
  · exact (List.mem_erase_of_ne hne_q2).mpr ((List.mem_cons.mp hv.1.2.1).resolve_left hne_p2)

theorem exists_mem_matchingEnum_canonTiling {cells : List Cell} (hn : cells.Nodup)
    {cm : Tiling} (hcm : CanonicalMatching cells cm) :
    ∃ m ∈ matchingEnum cells, canonTiling m = cm := by
  induction cells using matchingEnum.induct generalizing cm with
  | case1 =>
    have hnil : cm = [] := tilingCells_eq_nil (List.Perm.eq_nil hcm.covers)
    subst cm
    exact ⟨[], by rw [matchingEnum.eq_1]; simp, rfl⟩
  | case2 p rest ih =>
    rcases List.nodup_cons.mp hn with ⟨hp_not, hnr⟩
    have hp_tc : p ∈ tilingCells cm := hcm.covers.mem_iff.mpr (by simp)
    obtain ⟨d, hd, hpd⟩ := List.mem_flatMap.mp hp_tc
    have hv := hcm.valid d hd
    have hpd' : p = d.1 ∨ p = d.2 := by simpa [dominoCells] using hpd
    have ⟨q, hq_rest, hadj, hd_eq⟩ :
        ∃ q, q ∈ rest ∧ adjacent p q = true ∧ d = canonDomino (p, q) := by
      rcases hpd' with h1 | h2
      · refine ⟨d.2, ?_, ?_, ?_⟩
        · exact (List.mem_cons.mp hv.1.2.1).resolve_left (fun h =>
            adjacent_ne hv.1.2.2 (h1.symm.trans h.symm))
        · rw [h1]; exact hv.1.2.2
        · have heq : d = (p, d.2) := Prod.ext h1.symm rfl
          rw [heq] at hv ⊢
          exact (canonDomino_of_le hv.2).symm
      · refine ⟨d.1, ?_, ?_, ?_⟩
        · exact (List.mem_cons.mp hv.1.1).resolve_left (fun h =>
            adjacent_ne hv.1.2.2 (h.trans h2))
        · rw [h2, adjacent_comm]; exact hv.1.2.2
        · have hne : d.1 ≠ p := fun h => adjacent_ne hv.1.2.2 (h.trans h2)
          have hnotle : cellLe p d.1 = false := by
            cases h : cellLe p d.1 with
            | false => rfl
            | true =>
              rw [h2] at h
              exact absurd (cellLe_antisymm hv.2 h) (adjacent_ne hv.1.2.2)
          have heq : d = (d.1, p) := Prod.ext rfl h2.symm
          rw [heq]
          simp [canonDomino, hnotle]
    have hcm' := canonicalMatching_erase hcm hd hd_eq
    obtain ⟨n, hn_mem, hcn⟩ := ih q (hnr.erase q) hcm'
    refine ⟨(p, q) :: n, ?_, ?_⟩
    · rw [matchingEnum.eq_2]
      apply List.mem_flatMap.mpr
      refine ⟨q, List.mem_filter.mpr ⟨hq_rest, hadj⟩, ?_⟩
      exact List.mem_map.mpr ⟨n, hn_mem, rfl⟩
    · simp only [canonTiling, hcn, ← hd_eq]
      exact insertDomino_erase_eq hcm.sorted hd

theorem perm_of_nodup_mem_iff {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.refl _
    | cons a _ => exact absurd ((hiff a).mpr (by simp)) (by simp)
  | cons a t₁ ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha_not, ht₁⟩
    have ha₂ : a ∈ l₂ := (hiff a).mp (by simp)
    have hp₂ : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha₂
    have ht₂ : (l₂.erase a).Nodup := h2.erase a
    have ha_not₂ : a ∉ l₂.erase a := List.Nodup.not_mem_erase h2
    have hiff' : ∀ x, x ∈ t₁ ↔ x ∈ l₂.erase a := by
      intro x
      by_cases hxa : x = a
      · subst x; simp [ha_not, ha_not₂]
      · rw [List.mem_erase_of_ne hxa, ← hiff x]
        simp [hxa]
    exact (List.Perm.cons a (ih ht₁ ht₂ hiff')).trans hp₂.symm

theorem canonicalMatching_iff_of_perm {cells₁ cells₂ : List Cell}
    (hp : cells₁.Perm cells₂) (cm : Tiling) :
    CanonicalMatching cells₁ cm ↔ CanonicalMatching cells₂ cm := by
  constructor
  · intro h
    refine ⟨?_, h.nodup, h.disjoint, h.covers.trans hp, h.sorted⟩
    intro d hd
    have hv := h.valid d hd
    exact ⟨⟨hp.mem_iff.mp hv.1.1, hp.mem_iff.mp hv.1.2.1, hv.1.2.2⟩, hv.2⟩
  · intro h
    refine ⟨?_, h.nodup, h.disjoint, h.covers.trans hp.symm, h.sorted⟩
    intro d hd
    have hv := h.valid d hd
    exact ⟨⟨hp.mem_iff.mpr hv.1.1, hp.mem_iff.mpr hv.1.2.1, hv.1.2.2⟩, hv.2⟩

theorem canonTiling_map_matchingEnum_nodup {cells : List Cell} (hn : cells.Nodup) :
    ((matchingEnum cells).map canonTiling).Nodup := by
  have hnd := matchingEnum_nodup_of_nodup hn
  -- Prove pairwise inequality using injectivity on elements of `matchingEnum cells`.
  have hgen : ∀ (l : List Tiling), l.Nodup → (∀ m ∈ l, m ∈ matchingEnum cells) →
      (l.map canonTiling).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a rest ih =>
      intro hl hsub
      rcases List.nodup_cons.mp hl with ⟨ha_not, hrest⟩
      apply List.nodup_cons.mpr
      refine ⟨?_, ih hrest (fun m hm => hsub m (by simp [hm]))⟩
      intro hm
      obtain ⟨b, hb, hcb⟩ := List.mem_map.mp hm
      have heq := canonTiling_inj_on_matchingEnum hn (hsub b (by simp [hb]))
        (hsub a (by simp)) hcb
      exact ha_not (heq ▸ hb)
  exact hgen (matchingEnum cells) hnd (fun _ hm => hm)

theorem mem_canonTiling_map_matchingEnum_iff {cells : List Cell} (hn : cells.Nodup) (cm : Tiling) :
    cm ∈ (matchingEnum cells).map canonTiling ↔ CanonicalMatching cells cm := by
  constructor
  · intro h
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact canonTiling_canonical_of_mem hn hm
  · intro hcm
    obtain ⟨m, hm, hcm_eq⟩ := exists_mem_matchingEnum_canonTiling hn hcm
    exact List.mem_map.mpr ⟨m, hm, hcm_eq⟩

/-- `TilingCount` is invariant under arbitrary permutations of a duplicate-free board. -/
theorem tilingCount_perm {cells₁ cells₂ : List Cell}
    (hn : cells₁.Nodup) (hp : cells₁.Perm cells₂) :
    TilingCount cells₁ = TilingCount cells₂ := by
  have hn₂ : cells₂.Nodup := hp.nodup_iff.mp hn
  have hnd₁ := canonTiling_map_matchingEnum_nodup hn
  have hnd₂ := canonTiling_map_matchingEnum_nodup hn₂
  have hiff : ∀ cm, cm ∈ (matchingEnum cells₁).map canonTiling ↔
      cm ∈ (matchingEnum cells₂).map canonTiling := by
    intro cm
    rw [mem_canonTiling_map_matchingEnum_iff hn, mem_canonTiling_map_matchingEnum_iff hn₂]
    exact canonicalMatching_iff_of_perm hp cm
  have hlen := (perm_of_nodup_mem_iff hnd₁ hnd₂ hiff).length_eq
  simpa [TilingCount] using hlen

theorem tilingCount_sortCells {cells : List Cell} (hn : cells.Nodup) :
    TilingCount (sortCells cells) = TilingCount cells :=
  tilingCount_perm (sortCells_nodup hn) (sortCells_perm cells)

theorem tilingCount_sortCells_map {f : Cell → Cell}
    (hinj : ∀ a b, f a = f b → a = b)
    (hadj : ∀ a b, adjacent (f a) (f b) = adjacent a b)
    {cells : List Cell} (hn : cells.Nodup) :
    TilingCount (sortCells (cells.map f)) = TilingCount cells := by
  have hn_map : (cells.map f).Nodup := nodup_map_of_injective hinj hn
  rw [tilingCount_sortCells hn_map, tilingCount_map hinj hadj]

theorem tilingCount_sortCells_translate (d : Cell) {cells : List Cell} (hn : cells.Nodup) :
    TilingCount (sortCells (cells.map (translateCell d))) = TilingCount cells :=
  tilingCount_sortCells_map (translateCell_injective d) (adjacent_translateCell d) hn

theorem tilingCount_sortCells_transpose {cells : List Cell} (hn : cells.Nodup) :
    TilingCount (sortCells (cells.map transposeCell)) = TilingCount cells :=
  tilingCount_sortCells_map transposeCell_injective adjacent_transposeCell hn

/-! # Connectivity invariance under permutations and graph isomorphisms -/

theorem boardConnected_of_perm {cells₁ cells₂ : List Cell}
    (hp : cells₁.Perm cells₂) (hc : BoardConnected cells₁) : BoardConnected cells₂ := by
  intro p hp2 q hq2
  obtain ⟨path, hhead, hlast, hmem, hpath⟩ := hc p (hp.mem_iff.mpr hp2) q (hp.mem_iff.mpr hq2)
  exact ⟨path, hhead, hlast, fun x hx => hp.mem_iff.mp (hmem x hx), hpath⟩

theorem cellPath_map {f : Cell → Cell}
    (hadj : ∀ a b, adjacent (f a) (f b) = adjacent a b) :
    ∀ {path : List Cell}, CellPath path → CellPath (path.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | p :: q :: rest, ⟨h1, h2⟩ =>
    ⟨by rw [hadj]; exact h1, cellPath_map hadj h2⟩

theorem head?_map {α β : Type} (f : α → β) : ∀ (l : List α), (l.map f).head? = l.head?.map f
  | [] => rfl
  | _ :: _ => rfl

theorem getLast?_map {α β : Type} (f : α → β) :
    ∀ (l : List α), (l.map f).getLast? = l.getLast?.map f
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [List.map_cons, List.getLast?_cons_cons]
    exact getLast?_map f (b :: rest)

theorem boardConnected_map {f : Cell → Cell}
    (hadj : ∀ a b, adjacent (f a) (f b) = adjacent a b)
    {cells : List Cell} (hc : BoardConnected cells) : BoardConnected (cells.map f) := by
  intro p' hp' q' hq'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
  obtain ⟨path, hhead, hlast, hmem, hpath⟩ := hc p hp q hq
  refine ⟨path.map f, ?_, ?_, ?_, cellPath_map hadj hpath⟩
  · rw [head?_map, hhead]; rfl
  · rw [getLast?_map, hlast]; rfl
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨y, hmem y hy, rfl⟩

theorem boardConnected_sortCells_map {f : Cell → Cell}
    (hadj : ∀ a b, adjacent (f a) (f b) = adjacent a b)
    {cells : List Cell} (hc : BoardConnected cells) :
    BoardConnected (sortCells (cells.map f)) :=
  boardConnected_of_perm (sortCells_perm _).symm (boardConnected_map hadj hc)

end Domino32
