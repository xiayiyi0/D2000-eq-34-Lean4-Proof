import Domino32.Kasteleyn
import Domino32.MatrixIneq
import Domino32.Pillar3Reduction
import Domino32.Pillar2Bound

namespace Domino32

/-! # Pillar 2 Main Theorem: Kasteleyn Gram Matrix + 4-Color Schur Bound (`E ≤ 46 → T ≤ 1894`)

Discharges `hPillar2` in `no32_of_pillar2_pillar4` completely with zero Mathlib and zero `Lean.ofReduceBool`:
1. Defines `cellDeg`, `colDist2`, `colDeg`, and `xVal` on any finite board `V`.
2. Proves the exact 4-color Gram-matrix bound (`gram_four_color_sq_bound`) once for any monochromatic
   block `(L₁, L₂)` using `fischer_ineq`, `det_permCongr`, and `bipartite_block_sq_bound`.
3. Applies it to both `M_B = K Kᵀ` and `M_W = Kᵀ K`, multiplies them, and applies `Matrix.amgm_pow2 5`
   to obtain `32^32 * T^8 ≤ (∏ d(u))^2 * (32 - ∑ x_u)^32`.
4. Proves the collinear distance-2 edge lower bound `∑ c(u) ≥ 4 n₄ + 2 n₃` and the two 10-case
   pointwise `1/(ab)` bounds to get `pillar2X n3 n4 ≤ ∑ x_u`.
5. Combines with `pillar2_degseq_bound` to prove:
   - `pillar2_low_edge_bound`: `TilingCount cells ≤ 1894`
   - `pillar2_low_edge_ne_2000`: `TilingCount cells ≠ 2000`
   - `no32_of_pillar4` and `no_below_34_of_pillar4`.
-/

/-! ## Section 1: List sum/product helpers and Fin/List bridges -/

private theorem mem_finRange_p2 {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have h1 : i = (List.finRange n)[i.val]'(by simp) := by
    simp only [List.getElem_finRange]; exact Fin.ext rfl
  rw [h1]; exact List.getElem_mem _

private theorem getElem_inj_p2 {α : Type} {l : List α} (hn : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    rcases List.nodup_cons.mp hn with ⟨ha_not, has⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) ha_not
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) ha_not
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih has (by simpa using hi) (by simpa using hj) heq)

private theorem perm_of_nodup_mem_iff_p2 {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.refl []
    | cons b bs => exfalso; exact absurd ((hm b).mpr (by simp)) (by simp)
  | cons a as ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha_not, has⟩
    have ha2 : a ∈ l₂ := (hm a).mp (by simp)
    have hperm := List.perm_cons_erase ha2
    have h2' : (l₂.erase a).Nodup := (List.nodup_cons.mp (hperm.nodup_iff.mp h2)).2
    have hm' : ∀ x, x ∈ as ↔ x ∈ l₂.erase a := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        exact ⟨fun h => absurd h ha_not, fun h => absurd h (List.nodup_cons.mp (hperm.nodup_iff.mp h2)).1⟩
      · rw [List.mem_erase_of_ne hxa, ← hm x]; simp [hxa]
    exact (List.Perm.cons a (ih has h2' hm')).trans hperm.symm

def prodList : List Q → Q
  | [] => 1
  | x :: xs => x * prodList xs

@[simp] theorem prodList_nil : prodList [] = 1 := rfl
@[simp] theorem prodList_cons (x : Q) (xs : List Q) : prodList (x :: xs) = x * prodList xs := rfl

theorem prodList_append (l₁ l₂ : List Q) : prodList (l₁ ++ l₂) = prodList l₁ * prodList l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, prodList_nil]; domino_ring
  | cons x xs ih => simp only [List.cons_append, prodList_cons, ih]; domino_ring

theorem prodList_perm {l₁ l₂ : List Q} (h : l₁.Perm l₂) : prodList l₁ = prodList l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [prodList_cons, ih]
  | swap x y l => simp only [prodList_cons]; domino_ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem prodList_map_congr {α : Type} {l : List α} {f g : α → Q}
    (h : ∀ x ∈ l, f x = g x) : prodList (l.map f) = prodList (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, prodList_cons, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem prodList_nonneg {l : List Q} (h : ∀ x ∈ l, (0 : Q) ≤ x) : (0 : Q) ≤ prodList l := by
  induction l with
  | nil => exact Q.natCast_nonneg 1
  | cons x xs ih =>
    exact Q.mul_nonneg (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumList_perm {l₁ l₂ : List Q} (h : l₁.Perm l₂) : sumList l₁ = sumList l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumList_cons, ih]
  | swap x y l => simp only [sumList_cons]; domino_ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumList_le_sumList {α : Type} (l : List α) (f g : α → Q)
    (h : ∀ x ∈ l, f x ≤ g x) : sumList (l.map f) ≤ sumList (l.map g) := by
  induction l with
  | nil => exact Q.le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, sumList_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    exact Q.le_trans (q_add_le_add_right h1 _) (q_add_le_add_left h2 _)

theorem sumList_add {α : Type} (l : List α) (f g : α → Q) :
    sumList (l.map (fun x => f x + g x)) = sumList (l.map f) + sumList (l.map g) := by
  induction l with
  | nil => simp only [List.map_nil, sumList_nil]; domino_ring
  | cons a as ih => simp only [List.map_cons, sumList_cons, ih]; domino_ring

theorem sumList_sub {α : Type} (l : List α) (f g : α → Q) :
    sumList (l.map (fun x => f x - g x)) = sumList (l.map f) - sumList (l.map g) := by
  induction l with
  | nil => simp only [List.map_nil, sumList_nil]; domino_ring
  | cons a as ih => simp only [List.map_cons, sumList_cons, ih]; domino_ring

theorem sumList_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Q) :
    sumList (l₁.map (fun a => sumList (l₂.map (fun b => f a b)))) =
    sumList (l₂.map (fun b => sumList (l₁.map (fun a => f a b)))) := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, sumList_nil]
    symm
    induction l₂ with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, sumList_cons]
      rw [ih]; domino_ring
  | cons a as ih =>
    simp only [List.map_cons, sumList_cons, ih]
    rw [← sumList_add]

theorem matrix_prod_eq_prodList {n : Nat} (f : Fin n → Q) :
    Matrix.prod f = prodList ((List.finRange n).map f) := by
  unfold Matrix.prod
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.foldr_cons, List.map_cons, prodList_cons, ih]

theorem list_map_finRange_getElem {α : Type} (l : List α) :
    (List.finRange l.length).map (fun i : Fin l.length => l[i.val]) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp [Fin.cast]

theorem matrix_sum_list {α : Type} (l : List α) (f : α → Q) :
    Matrix.sum (fun i : Fin l.length => f l[i.val]) = sumList (l.map f) := by
  rw [matrix_sum_eq_sumList]
  have hmap : (List.finRange l.length).map (fun i : Fin l.length => f l[i.val]) =
      ((List.finRange l.length).map (fun i : Fin l.length => l[i.val])).map f := by
    rw [List.map_map]; rfl
  rw [hmap, list_map_finRange_getElem]

theorem matrix_prod_list {α : Type} (l : List α) (f : α → Q) :
    Matrix.prod (fun i : Fin l.length => f l[i.val]) = prodList (l.map f) := by
  rw [matrix_prod_eq_prodList]
  have hmap : (List.finRange l.length).map (fun i : Fin l.length => f l[i.val]) =
      ((List.finRange l.length).map (fun i : Fin l.length => l[i.val])).map f := by
    rw [List.map_map]; rfl
  rw [hmap, list_map_finRange_getElem]

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

@[simp] theorem sumNat_nil : sumNat [] = 0 := rfl
@[simp] theorem sumNat_cons (x : Nat) (xs : List Nat) : sumNat (x :: xs) = x + sumNat xs := rfl

theorem sumNat_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat (l.map (fun x => f x + g x)) = sumNat (l.map f) + sumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, sumNat_cons, ih]; omega

theorem sumNat_cast_Q {α : Type} (l : List α) (f : α → Nat) :
    ((sumNat (l.map f) : Nat) : Q) = sumList (l.map (fun x => ((f x : Nat) : Q))) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, sumNat_cons, sumList_cons, Q.natCast_add, ih]

theorem sumNat_countP {α : Type} (l : List α) (p : α → Bool) :
    sumNat (l.map (fun x => if p x then 1 else 0)) = l.countP p := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, sumNat_cons, List.countP_cons, ih]
    cases p a <;> simp <;> omega

theorem perm_filter_split {α : Type} (l : List α) (p : α → Bool) :
    l.Perm (l.filter p ++ l.filter (fun x => !p x)) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons a ih).trans List.perm_middle.symm
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons a ih

theorem countP_eq_of_bij {α : Type} [DecidableEq α] {l : List α} (hn : l.Nodup)
    (p q : α → Bool) (f g : α → α)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x)
    (h1 : ∀ x ∈ l, p x = true → f x ∈ l ∧ q (f x) = true)
    (h2 : ∀ y ∈ l, q y = true → g y ∈ l ∧ p (g y) = true) :
    l.countP p = l.countP q := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hf_inj : ∀ a b, f a = f b → a = b := fun a b h => by rw [← hfg a, ← hfg b, h]
  have hmap_nod : ((l.filter p).map f).Nodup := nodup_map_of_injective hf_inj (hn.filter p)
  have hperm : ((l.filter p).map f).Perm (l.filter q) := by
    apply perm_of_nodup_mem_iff_p2 hmap_nod (hn.filter q)
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rcases List.mem_filter.mp hx with ⟨hxl, hpx⟩
      exact List.mem_filter.mpr (h1 x hxl hpx)
    · intro hy
      rcases List.mem_filter.mp hy with ⟨hyl, hqy⟩
      exact List.mem_map.mpr ⟨g y, List.mem_filter.mpr (h2 y hyl hqy), hgf y⟩
  have hlen := hperm.length_eq
  rwa [List.length_map] at hlen

/-! ## Section 2: Grid degree `cellDeg`, collinear distance-2 `colDist2`, and `xVal` -/

def cellDeg (V : List Cell) (u : Cell) : Nat := (V.filter (adjacent u)).length

def colDist2 (V : List Cell) (u v : Cell) : Bool :=
  (decide (v = rightCell (rightCell u) ∧ rightCell u ∈ V)) ||
  (decide (v = leftCell (leftCell u) ∧ leftCell u ∈ V)) ||
  (decide (v = upCell (upCell u) ∧ upCell u ∈ V)) ||
  (decide (v = downCell (downCell u) ∧ downCell u ∈ V))

def colDeg (V : List Cell) (u : Cell) : Nat := (V.filter (colDist2 V u)).length

noncomputable def xVal (V : List Cell) (u : Cell) : Q :=
  sumList (V.map (fun v =>
    if colDist2 V u v then Q.inv ((cellDeg V u : Nat) : Q) * Q.inv ((cellDeg V v : Nat) : Q)
    else 0))

theorem cellDeg_eq_four_sum {V : List Cell} (hV : V.Nodup) (u : Cell) :
    cellDeg V u =
      (if rightCell u ∈ V then 1 else 0) +
      (if leftCell u ∈ V then 1 else 0) +
      (if upCell u ∈ V then 1 else 0) +
      (if downCell u ∈ V then 1 else 0) := by
  let four : List Cell := [rightCell u, leftCell u, upCell u, downCell u]
  have hfour_nod : four.Nodup := by
    apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
    · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false, rightCell, leftCell, upCell, downCell, Prod.mk.injEq] at h; omega
    · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
      · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false, leftCell, upCell, downCell, Prod.mk.injEq] at h; omega
      · apply List.nodup_cons.mpr; refine ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
        intro h; simp only [List.mem_cons, List.not_mem_nil, or_false, upCell, downCell, Prod.mk.injEq] at h; omega
  have hperm : (V.filter (adjacent u)).Perm (four.filter (fun w => decide (w ∈ V))) := by
    apply perm_of_nodup_mem_iff_p2 (hV.filter _) (hfour_nod.filter _)
    intro w
    cases w with | mk wr wc =>
    simp only [List.mem_filter, decide_eq_true_eq, four, List.mem_cons, List.not_mem_nil, or_false,
      adjacent, Cell.row, Cell.col, rightCell, leftCell, upCell, downCell,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hwV, h⟩
      refine ⟨?_, hwV⟩
      rcases h with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
      · right; left; exact ⟨hr.symm, by omega⟩
      · left; exact ⟨hr.symm, by omega⟩
      · right; right; right; exact ⟨by omega, hc.symm⟩
      · right; right; left; exact ⟨by omega, hc.symm⟩
    · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩, hwV⟩
      · exact ⟨hwV, Or.inl ⟨h1.symm, Or.inr (by omega)⟩⟩
      · exact ⟨hwV, Or.inl ⟨h1.symm, Or.inl (by omega)⟩⟩
      · exact ⟨hwV, Or.inr ⟨h2.symm, Or.inr (by omega)⟩⟩
      · exact ⟨hwV, Or.inr ⟨h2.symm, Or.inl (by omega)⟩⟩
  unfold cellDeg
  rw [hperm.length_eq]
  simp only [four, List.filter_cons, List.filter_nil, decide_eq_true_eq]
  by_cases h1 : rightCell u ∈ V <;> by_cases h2 : leftCell u ∈ V <;>
    by_cases h3 : upCell u ∈ V <;> by_cases h4 : downCell u ∈ V <;>
    simp [h1, h2, h3, h4]

theorem cellDeg_le_4 {V : List Cell} (hV : V.Nodup) (u : Cell) : cellDeg V u ≤ 4 := by
  rw [cellDeg_eq_four_sum hV u]
  split <;> split <;> split <;> split <;> omega

theorem sum_cellDeg_eq_two_edgeCount {V : List Cell} (hV : V.Nodup) :
    sumNat (V.map (cellDeg V)) = 2 * edgeCount V := by
  have hcongr : V.map (cellDeg V) = V.map (fun u =>
      ((if rightCell u ∈ V then 1 else 0) + (if leftCell u ∈ V then 1 else 0)) +
      ((if upCell u ∈ V then 1 else 0) + (if downCell u ∈ V then 1 else 0))) := by
    apply List.map_congr_left
    intro u _; rw [cellDeg_eq_four_sum hV u]; omega
  rw [hcongr, sumNat_add, sumNat_add, sumNat_add]
  have hR : sumNat (V.map (fun u => if rightCell u ∈ V then 1 else 0)) = horizontalEdges V := by
    simpa [horizontalEdges, decide_eq_true_eq] using sumNat_countP V (fun u => decide (rightCell u ∈ V))
  have hL : sumNat (V.map (fun u => if leftCell u ∈ V then 1 else 0)) = horizontalEdges V := by
    have h1 := sumNat_countP V (fun u => decide (leftCell u ∈ V))
    have h2 : V.countP (fun u => decide (leftCell u ∈ V)) = horizontalEdges V := by
      unfold horizontalEdges
      exact countP_eq_of_bij hV _ _ leftCell rightCell right_left left_right
        (fun x hx h => ⟨of_decide_eq_true h, decide_eq_true (by rwa [right_left])⟩)
        (fun y hy h => ⟨of_decide_eq_true h, decide_eq_true (by rwa [left_right])⟩)
    simpa [decide_eq_true_eq, h2] using h1
  have hU : sumNat (V.map (fun u => if upCell u ∈ V then 1 else 0)) = verticalEdges V := by
    simpa [verticalEdges, decide_eq_true_eq] using sumNat_countP V (fun u => decide (upCell u ∈ V))
  have hD : sumNat (V.map (fun u => if downCell u ∈ V then 1 else 0)) = verticalEdges V := by
    have h1 := sumNat_countP V (fun u => decide (downCell u ∈ V))
    have hud : ∀ p, upCell (downCell p) = p := fun p => Prod.ext (by simp [upCell, downCell]) rfl
    have hdu : ∀ p, downCell (upCell p) = p := fun p => Prod.ext (by simp [upCell, downCell]) rfl
    have h2 : V.countP (fun u => decide (downCell u ∈ V)) = verticalEdges V := by
      unfold verticalEdges
      exact countP_eq_of_bij hV _ _ downCell upCell hud hdu
        (fun x hx h => ⟨of_decide_eq_true h, decide_eq_true (by rwa [hud])⟩)
        (fun y hy h => ⟨of_decide_eq_true h, decide_eq_true (by rwa [hdu])⟩)
    simpa [decide_eq_true_eq, h2] using h1
  rw [hR, hL, hU, hD]; unfold edgeCount; omega

private theorem colDist2_symm_aux (V : List Cell) (u v : Cell) (h : colDist2 V u v = true) :
    colDist2 V v u = true := by
  cases u with | mk ur uc =>
  cases v with | mk vr vc =>
  simp only [colDist2, Bool.or_eq_true, decide_eq_true_eq, rightCell, leftCell, upCell, downCell, Prod.mk.injEq] at h ⊢
  rcases h with (((⟨⟨h1, h2⟩, hm⟩ | ⟨⟨h1, h2⟩, hm⟩) | ⟨⟨h1, h2⟩, hm⟩) | ⟨⟨h1, h2⟩, hm⟩)
  · left; left; right
    have hmid : (ur, uc + 1) = (vr, vc - 1) := Prod.ext h1.symm (by omega)
    exact ⟨⟨h1.symm, by omega⟩, hmid ▸ hm⟩
  · left; left; left
    have hmid : (ur, uc - 1) = (vr, vc + 1) := Prod.ext h1.symm (by omega)
    exact ⟨⟨h1.symm, by omega⟩, hmid ▸ hm⟩
  · right
    have hmid : (ur + 1, uc) = (vr - 1, vc) := Prod.ext (by omega) h2.symm
    exact ⟨⟨by omega, h2.symm⟩, hmid ▸ hm⟩
  · left; right
    have hmid : (ur - 1, uc) = (vr + 1, vc) := Prod.ext (by omega) h2.symm
    exact ⟨⟨by omega, h2.symm⟩, hmid ▸ hm⟩

theorem colDist2_comm (V : List Cell) (u v : Cell) : colDist2 V u v = colDist2 V v u :=
  Bool.eq_iff_iff.mpr ⟨colDist2_symm_aux V u v, colDist2_symm_aux V v u⟩

theorem colDeg_eq_four_sum {V : List Cell} (hV : V.Nodup) (u : Cell) :
    colDeg V u =
      (if rightCell (rightCell u) ∈ V ∧ rightCell u ∈ V then 1 else 0) +
      (if leftCell (leftCell u) ∈ V ∧ leftCell u ∈ V then 1 else 0) +
      (if upCell (upCell u) ∈ V ∧ upCell u ∈ V then 1 else 0) +
      (if downCell (downCell u) ∈ V ∧ downCell u ∈ V then 1 else 0) := by
  let four2 : List Cell := [rightCell (rightCell u), leftCell (leftCell u), upCell (upCell u), downCell (downCell u)]
  have hfour_nod : four2.Nodup := by
    apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
    · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false, rightCell, leftCell, upCell, downCell, Prod.mk.injEq] at h; omega
    · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
      · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false, leftCell, upCell, downCell, Prod.mk.injEq] at h; omega
      · apply List.nodup_cons.mpr; refine ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
        intro h; simp only [List.mem_cons, List.not_mem_nil, or_false, upCell, downCell, Prod.mk.injEq] at h; omega
  have hperm : (V.filter (colDist2 V u)).Perm (four2.filter (fun w => decide (w ∈ V ∧ colDist2 V u w = true))) := by
    apply perm_of_nodup_mem_iff_p2 (hV.filter _) (hfour_nod.filter _)
    intro w
    simp only [List.mem_filter, decide_eq_true_eq, four2, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hwV, hc⟩
      refine ⟨?_, hwV, hc⟩
      simp only [colDist2, Bool.or_eq_true, decide_eq_true_eq] at hc
      rcases hc with ((⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro ⟨_, hwV, hc⟩; exact ⟨hwV, hc⟩
  unfold colDeg
  rw [hperm.length_eq]
  have hcR : colDist2 V u (rightCell (rightCell u)) = decide (rightCell u ∈ V) := by
    apply Bool.eq_iff_iff.mpr
    simp only [colDist2, Bool.or_eq_true, decide_eq_true_eq, rightCell, leftCell, upCell, downCell, Prod.mk.injEq]
    constructor
    · rintro (((⟨_, hm⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩)
      · exact hm
      · omega
      · omega
      · omega
    · intro hm; left; left; left; exact ⟨by first | trivial | exact ⟨by omega, by omega⟩, hm⟩
  have hcL : colDist2 V u (leftCell (leftCell u)) = decide (leftCell u ∈ V) := by
    apply Bool.eq_iff_iff.mpr
    simp only [colDist2, Bool.or_eq_true, decide_eq_true_eq, rightCell, leftCell, upCell, downCell, Prod.mk.injEq]
    constructor
    · rintro (((⟨h, _⟩ | ⟨_, hm⟩) | ⟨h, _⟩) | ⟨h, _⟩)
      · omega
      · exact hm
      · omega
      · omega
    · intro hm; left; left; right; exact ⟨by first | trivial | exact ⟨by omega, by omega⟩, hm⟩
  have hcU : colDist2 V u (upCell (upCell u)) = decide (upCell u ∈ V) := by
    apply Bool.eq_iff_iff.mpr
    simp only [colDist2, Bool.or_eq_true, decide_eq_true_eq, rightCell, leftCell, upCell, downCell, Prod.mk.injEq]
    constructor
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨_, hm⟩) | ⟨h, _⟩)
      · omega
      · omega
      · exact hm
      · omega
    · intro hm; left; right; exact ⟨by first | trivial | exact ⟨by omega, by omega⟩, hm⟩
  have hcD : colDist2 V u (downCell (downCell u)) = decide (downCell u ∈ V) := by
    apply Bool.eq_iff_iff.mpr
    simp only [colDist2, Bool.or_eq_true, decide_eq_true_eq, rightCell, leftCell, upCell, downCell, Prod.mk.injEq]
    constructor
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨_, hm⟩)
      · omega
      · omega
      · omega
      · exact hm
    · intro hm; right; exact ⟨by first | trivial | exact ⟨by omega, by omega⟩, hm⟩
  simp only [four2, List.filter_cons, List.filter_nil, hcR, hcL, hcU, hcD, decide_eq_true_eq]
  by_cases h1 : rightCell (rightCell u) ∈ V ∧ rightCell u ∈ V <;>
    by_cases h2 : leftCell (leftCell u) ∈ V ∧ leftCell u ∈ V <;>
    by_cases h3 : upCell (upCell u) ∈ V ∧ upCell u ∈ V <;>
    by_cases h4 : downCell (downCell u) ∈ V ∧ downCell u ∈ V <;>
    simp [h1, h2, h3, h4]

theorem colDeg_le_cellDeg {V : List Cell} (hV : V.Nodup) (u : Cell) :
    colDeg V u ≤ cellDeg V u := by
  rw [colDeg_eq_four_sum hV u, cellDeg_eq_four_sum hV u]
  have h1 : (if rightCell (rightCell u) ∈ V ∧ rightCell u ∈ V then 1 else 0) ≤ (if rightCell u ∈ V then 1 else 0) := by
    by_cases a : rightCell u ∈ V <;> by_cases b : rightCell (rightCell u) ∈ V <;> simp [a, b]
  have h2 : (if leftCell (leftCell u) ∈ V ∧ leftCell u ∈ V then 1 else 0) ≤ (if leftCell u ∈ V then 1 else 0) := by
    by_cases a : leftCell u ∈ V <;> by_cases b : leftCell (leftCell u) ∈ V <;> simp [a, b]
  have h3 : (if upCell (upCell u) ∈ V ∧ upCell u ∈ V then 1 else 0) ≤ (if upCell u ∈ V then 1 else 0) := by
    by_cases a : upCell u ∈ V <;> by_cases b : upCell (upCell u) ∈ V <;> simp [a, b]
  have h4 : (if downCell (downCell u) ∈ V ∧ downCell u ∈ V then 1 else 0) ≤ (if downCell u ∈ V then 1 else 0) := by
    by_cases a : downCell u ∈ V <;> by_cases b : downCell (downCell u) ∈ V <;> simp [a, b]
  omega

theorem sum_colDeg_ge {V : List Cell} (hV : V.Nodup) :
    4 * (V.countP (fun u => decide (cellDeg V u = 4))) +
    2 * (V.countP (fun u => decide (cellDeg V u = 3))) ≤
      sumNat (V.map (colDeg V)) := by
  have hcongr : V.map (colDeg V) = V.map (fun u =>
      ((if rightCell (rightCell u) ∈ V ∧ rightCell u ∈ V then 1 else 0) +
       (if leftCell (leftCell u) ∈ V ∧ leftCell u ∈ V then 1 else 0)) +
      ((if upCell (upCell u) ∈ V ∧ upCell u ∈ V then 1 else 0) +
       (if downCell (downCell u) ∈ V ∧ downCell u ∈ V then 1 else 0))) := by
    apply List.map_congr_left; intro u _; rw [colDeg_eq_four_sum hV u]; omega
  rw [hcongr, sumNat_add, sumNat_add, sumNat_add]
  let hMid (w : Cell) : Bool := decide (leftCell w ∈ V ∧ rightCell w ∈ V)
  let vMid (w : Cell) : Bool := decide (downCell w ∈ V ∧ upCell w ∈ V)
  have hud : ∀ p, upCell (downCell p) = p := fun p => Prod.ext (by simp [upCell, downCell]) rfl
  have hdu : ∀ p, downCell (upCell p) = p := fun p => Prod.ext (by simp [upCell, downCell]) rfl
  have hR : sumNat (V.map (fun u => if rightCell (rightCell u) ∈ V ∧ rightCell u ∈ V then 1 else 0)) = V.countP hMid := by
    have h1 := sumNat_countP V (fun u => decide (rightCell (rightCell u) ∈ V ∧ rightCell u ∈ V))
    have h2 : V.countP (fun u => decide (rightCell (rightCell u) ∈ V ∧ rightCell u ∈ V)) = V.countP hMid :=
      countP_eq_of_bij hV _ _ rightCell leftCell left_right right_left
        (fun x hx h => by
          rcases of_decide_eq_true h with ⟨hrr, hr⟩
          exact ⟨hr, decide_eq_true ⟨by rwa [left_right], hrr⟩⟩)
        (fun y hy h => by
          rcases of_decide_eq_true h with ⟨hl, hr⟩
          exact ⟨hl, decide_eq_true ⟨by rwa [right_left], by rwa [right_left]⟩⟩)
    rw [← h2, ← h1]; congr 1; apply List.map_congr_left; intro u _; simp only [decide_eq_true_eq]
  have hL : sumNat (V.map (fun u => if leftCell (leftCell u) ∈ V ∧ leftCell u ∈ V then 1 else 0)) = V.countP hMid := by
    have h1 := sumNat_countP V (fun u => decide (leftCell (leftCell u) ∈ V ∧ leftCell u ∈ V))
    have h2 : V.countP (fun u => decide (leftCell (leftCell u) ∈ V ∧ leftCell u ∈ V)) = V.countP hMid :=
      countP_eq_of_bij hV _ _ leftCell rightCell right_left left_right
        (fun x hx h => by
          rcases of_decide_eq_true h with ⟨hll, hl⟩
          exact ⟨hl, decide_eq_true ⟨hll, by rwa [right_left]⟩⟩)
        (fun y hy h => by
          rcases of_decide_eq_true h with ⟨hl, hr⟩
          exact ⟨hr, decide_eq_true ⟨by rwa [left_right], by rwa [left_right]⟩⟩)
    rw [← h2, ← h1]; congr 1; apply List.map_congr_left; intro u _; simp only [decide_eq_true_eq]
  have hU : sumNat (V.map (fun u => if upCell (upCell u) ∈ V ∧ upCell u ∈ V then 1 else 0)) = V.countP vMid := by
    have h1 := sumNat_countP V (fun u => decide (upCell (upCell u) ∈ V ∧ upCell u ∈ V))
    have h2 : V.countP (fun u => decide (upCell (upCell u) ∈ V ∧ upCell u ∈ V)) = V.countP vMid :=
      countP_eq_of_bij hV _ _ upCell downCell hdu hud
        (fun x hx h => by
          rcases of_decide_eq_true h with ⟨huu, hu⟩
          exact ⟨hu, decide_eq_true ⟨by rwa [hdu], huu⟩⟩)
        (fun y hy h => by
          rcases of_decide_eq_true h with ⟨hd, hu⟩
          exact ⟨hd, decide_eq_true ⟨by rwa [hud], by rwa [hud]⟩⟩)
    rw [← h2, ← h1]; congr 1; apply List.map_congr_left; intro u _; simp only [decide_eq_true_eq]
  have hD : sumNat (V.map (fun u => if downCell (downCell u) ∈ V ∧ downCell u ∈ V then 1 else 0)) = V.countP vMid := by
    have h1 := sumNat_countP V (fun u => decide (downCell (downCell u) ∈ V ∧ downCell u ∈ V))
    have h2 : V.countP (fun u => decide (downCell (downCell u) ∈ V ∧ downCell u ∈ V)) = V.countP vMid :=
      countP_eq_of_bij hV _ _ downCell upCell hud hdu
        (fun x hx h => by
          rcases of_decide_eq_true h with ⟨hdd, hd⟩
          exact ⟨hd, decide_eq_true ⟨hdd, by rwa [hud]⟩⟩)
        (fun y hy h => by
          rcases of_decide_eq_true h with ⟨hd, hu⟩
          exact ⟨hu, decide_eq_true ⟨by rwa [hdu], by rwa [hdu]⟩⟩)
    rw [← h2, ← h1]; congr 1; apply List.map_congr_left; intro u _; simp only [decide_eq_true_eq]
  rw [hR, hL, hU, hD]
  -- Pointwise on each `w ∈ V`: `4 * [d=4] + 2 * [d=3] ≤ 2 * ([hMid] + [vMid])`
  have hpt : ∀ w : Cell,
      (if cellDeg V w = 4 then 4 else 0) + (if cellDeg V w = 3 then 2 else 0) ≤
      (if hMid w then 2 else 0) + (if vMid w then 2 else 0) := by
    intro w
    rw [cellDeg_eq_four_sum hV w]
    simp only [hMid, vMid, decide_eq_true_eq]
    by_cases h1 : rightCell w ∈ V <;> by_cases h2 : leftCell w ∈ V <;>
      by_cases h3 : upCell w ∈ V <;> by_cases h4 : downCell w ∈ V <;>
      simp [h1, h2, h3, h4]
  have hsum_le : ∀ (L : List Cell) (f g : Cell → Nat), (∀ w ∈ L, f w ≤ g w) →
      sumNat (L.map f) ≤ sumNat (L.map g) := by
    intro L f g hfg
    induction L with
    | nil => exact Nat.le_refl 0
    | cons a as ih =>
      simp only [List.map_cons, sumNat_cons]
      have := hfg a (by simp)
      have := ih (fun w hw => hfg w (List.mem_cons_of_mem a hw))
      omega
  have htot := hsum_le V
    (fun w => (if cellDeg V w = 4 then 4 else 0) + (if cellDeg V w = 3 then 2 else 0))
    (fun w => (if hMid w then 2 else 0) + (if vMid w then 2 else 0))
    (fun w _ => hpt w)
  rw [sumNat_add, sumNat_add] at htot
  have hscale : ∀ (L : List Cell) (p : Cell → Bool) (c : Nat),
      sumNat (L.map (fun w => if p w then c else 0)) = c * L.countP p := by
    intro L p c
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, sumNat_cons, List.countP_cons, ih]
      cases p a <;> simp [Nat.mul_succ] <;> omega
  have h4 := hscale V (fun w => decide (cellDeg V w = 4)) 4
  have h3 := hscale V (fun w => decide (cellDeg V w = 3)) 2
  have hh := hscale V hMid 2
  have hv := hscale V vMid 2
  simp only [decide_eq_true_eq] at h4 h3
  rw [h4, h3, hh, hv] at htot
  omega

/-! ## Section 3: Bilinear lower bound `pillar2X n3 n4 ≤ sumList (V.map (xVal V))` -/

private theorem inv_ab_bound_36 {a b : Nat} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    (((10 - a - b : Nat) : Q)) * Q.inv ((36 : Nat) : Q) ≤
      Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q) := by
  have hnat : (10 - a - b) * (a * b) ≤ 36 := by
    have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  have hq : (((10 - a - b) * (a * b) : Nat) : Q) ≤ ((36 : Nat) : Q) := (Q.natCast_le_iff _ _).mpr hnat
  have hinv_nn : (0 : Q) ≤ Q.inv ((36 : Nat) : Q) * Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q) :=
    Q.mul_nonneg (Q.mul_nonneg (Q.inv_pos (Q.natCast_pos (by omega : 0 < 36))).1
      (Q.inv_pos (Q.natCast_pos (by omega : 0 < a))).1)
      (Q.inv_pos (Q.natCast_pos (by omega : 0 < b))).1
  have hm := Q.mul_le_mul_of_nonneg_right hq hinv_nn
  rw [Q.natCast_mul, Q.natCast_mul] at hm
  have ha_inv : ((a : Nat) : Q) * Q.inv ((a : Nat) : Q) = 1 := Q.mul_inv_cancel _ (Q.ne_zero_of_pos (Q.natCast_pos (by omega)))
  have hb_inv : ((b : Nat) : Q) * Q.inv ((b : Nat) : Q) = 1 := Q.mul_inv_cancel _ (Q.ne_zero_of_pos (Q.natCast_pos (by omega)))
  have h36_inv : ((36 : Nat) : Q) * Q.inv ((36 : Nat) : Q) = 1 := Q.mul_inv_cancel _ (Q.ne_zero_of_pos (Q.natCast_pos (by omega)))
  have hl : ((10 - a - b : Nat) : Q) * (((a : Nat) : Q) * ((b : Nat) : Q)) *
      (Q.inv ((36 : Nat) : Q) * Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q)) =
      ((10 - a - b : Nat) : Q) * Q.inv ((36 : Nat) : Q) := by
    calc ((10 - a - b : Nat) : Q) * (((a : Nat) : Q) * ((b : Nat) : Q)) *
          (Q.inv ((36 : Nat) : Q) * Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q))
        = ((10 - a - b : Nat) : Q) * Q.inv ((36 : Nat) : Q) *
          (((a : Nat) : Q) * Q.inv ((a : Nat) : Q)) * (((b : Nat) : Q) * Q.inv ((b : Nat) : Q)) := by domino_ring
      _ = ((10 - a - b : Nat) : Q) * Q.inv ((36 : Nat) : Q) * 1 * 1 := by rw [ha_inv, hb_inv]
      _ = ((10 - a - b : Nat) : Q) * Q.inv ((36 : Nat) : Q) := by domino_ring
  have hr : ((36 : Nat) : Q) * (Q.inv ((36 : Nat) : Q) * Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q)) =
      Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q) := by
    calc ((36 : Nat) : Q) * (Q.inv ((36 : Nat) : Q) * Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q))
        = (((36 : Nat) : Q) * Q.inv ((36 : Nat) : Q)) * (Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q)) := by domino_ring
      _ = 1 * (Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q)) := by rw [h36_inv]
      _ = Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q) := by domino_ring
  rwa [hl, hr] at hm

private theorem inv_ab_bound_48 {a b : Nat} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    (((11 - a - b : Nat) : Q)) * Q.inv ((48 : Nat) : Q) ≤
      Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q) := by
  have hnat : (11 - a - b) * (a * b) ≤ 48 := by
    have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  have hq : (((11 - a - b) * (a * b) : Nat) : Q) ≤ ((48 : Nat) : Q) := (Q.natCast_le_iff _ _).mpr hnat
  have hinv_nn : (0 : Q) ≤ Q.inv ((48 : Nat) : Q) * Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q) :=
    Q.mul_nonneg (Q.mul_nonneg (Q.inv_pos (Q.natCast_pos (by omega : 0 < 48))).1
      (Q.inv_pos (Q.natCast_pos (by omega : 0 < a))).1)
      (Q.inv_pos (Q.natCast_pos (by omega : 0 < b))).1
  have hm := Q.mul_le_mul_of_nonneg_right hq hinv_nn
  rw [Q.natCast_mul, Q.natCast_mul] at hm
  have ha_inv : ((a : Nat) : Q) * Q.inv ((a : Nat) : Q) = 1 := Q.mul_inv_cancel _ (Q.ne_zero_of_pos (Q.natCast_pos (by omega)))
  have hb_inv : ((b : Nat) : Q) * Q.inv ((b : Nat) : Q) = 1 := Q.mul_inv_cancel _ (Q.ne_zero_of_pos (Q.natCast_pos (by omega)))
  have h48_inv : ((48 : Nat) : Q) * Q.inv ((48 : Nat) : Q) = 1 := Q.mul_inv_cancel _ (Q.ne_zero_of_pos (Q.natCast_pos (by omega)))
  have hl : ((11 - a - b : Nat) : Q) * (((a : Nat) : Q) * ((b : Nat) : Q)) *
      (Q.inv ((48 : Nat) : Q) * Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q)) =
      ((11 - a - b : Nat) : Q) * Q.inv ((48 : Nat) : Q) := by
    calc ((11 - a - b : Nat) : Q) * (((a : Nat) : Q) * ((b : Nat) : Q)) *
          (Q.inv ((48 : Nat) : Q) * Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q))
        = ((11 - a - b : Nat) : Q) * Q.inv ((48 : Nat) : Q) *
          (((a : Nat) : Q) * Q.inv ((a : Nat) : Q)) * (((b : Nat) : Q) * Q.inv ((b : Nat) : Q)) := by domino_ring
      _ = ((11 - a - b : Nat) : Q) * Q.inv ((48 : Nat) : Q) * 1 * 1 := by rw [ha_inv, hb_inv]
      _ = ((11 - a - b : Nat) : Q) * Q.inv ((48 : Nat) : Q) := by domino_ring
  have hr : ((48 : Nat) : Q) * (Q.inv ((48 : Nat) : Q) * Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q)) =
      Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q) := by
    calc ((48 : Nat) : Q) * (Q.inv ((48 : Nat) : Q) * Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q))
        = (((48 : Nat) : Q) * Q.inv ((48 : Nat) : Q)) * (Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q)) := by domino_ring
      _ = 1 * (Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q)) := by rw [h48_inv]
      _ = Q.inv ((a : Nat) : Q) * Q.inv ((b : Nat) : Q) := by domino_ring
  rwa [hl, hr] at hm

theorem sum_xVal_ge_pillar2X {V : List Cell} (hV : V.Nodup)
    (hdeg_pos : ∀ u ∈ V, 1 ≤ cellDeg V u) :
    let n3 := V.countP (fun u => decide (cellDeg V u = 3))
    let n4 := V.countP (fun u => decide (cellDeg V u = 4))
    pillar2X n3 n4 ≤ sumList (V.map (xVal V)) := by
  intro n3 n4
  have hcol_ge := sum_colDeg_ge hV
  have hsum_ind : ∀ u : Cell, sumList (V.map (fun v => if colDist2 V u v then (1 : Q) else 0)) =
      ((colDeg V u : Nat) : Q) := by
    intro u
    have h1 := sumNat_cast_Q V (fun v => if colDist2 V u v then 1 else 0)
    have h2 := sumNat_countP V (colDist2 V u)
    rw [h2, List.countP_eq_length_filter] at h1
    change ((colDeg V u : Nat) : Q) = _ at h1
    rw [h1]
    apply sumList_map_congr; intro v _
    cases colDist2 V u v <;> rfl
  have hsum_const : ∀ (u : Cell) (c : Q),
      sumList (V.map (fun v => if colDist2 V u v then c else 0)) = c * ((colDeg V u : Nat) : Q) := by
    intro u c
    rw [← hsum_ind u, ← sumList_mul_left, List.map_map]
    apply sumList_map_congr; intro v _
    dsimp only [Function.comp_apply]
    by_cases hcd : colDist2 V u v = true
    · simp only [hcd, ↓reduceIte, Q.mul_one]
    · simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      rw [Q.mul_comm c 0, Q.zero_mul]
  -- Helper: double sum `∑_{u,v ∈ H_ord} (K - d(u) - d(v)) = ∑_u c(u) * (K - 2*d(u))`
  have hdouble : ∀ (K : Nat), 8 ≤ K →
      sumList (V.map (fun u => sumList (V.map (fun v =>
        if colDist2 V u v then ((K - cellDeg V u - cellDeg V v : Nat) : Q) else 0)))) =
      sumList (V.map (fun u => ((colDeg V u * (K - 2 * cellDeg V u) : Nat) : Q))) := by
    intro K hK
    have hsplit : ∀ u ∈ V, ∀ v ∈ V,
        (if colDist2 V u v then ((K - cellDeg V u - cellDeg V v : Nat) : Q) else 0) =
        (if colDist2 V u v then ((K : Nat) : Q) else 0) -
        ((if colDist2 V u v then ((cellDeg V u : Nat) : Q) else 0) +
         (if colDist2 V u v then ((cellDeg V v : Nat) : Q) else 0)) := by
      intro u _ v _
      have hu4 := cellDeg_le_4 hV u
      have hv4 := cellDeg_le_4 hV v
      cases colDist2 V u v
      · simp; domino_ring
      · simp only [↓reduceIte]
        have hadd : (K - cellDeg V u - cellDeg V v) + (cellDeg V u + cellDeg V v) = K := by omega
        have hq : ((K - cellDeg V u - cellDeg V v : Nat) : Q) +
            (((cellDeg V u : Nat) : Q) + ((cellDeg V v : Nat) : Q)) = ((K : Nat) : Q) := by
          rw [← Q.natCast_add, ← Q.natCast_add, hadd]
        rw [← hq]; domino_ring
    have hstep1 : sumList (V.map (fun u => sumList (V.map (fun v =>
          if colDist2 V u v then ((K - cellDeg V u - cellDeg V v : Nat) : Q) else 0)))) =
        sumList (V.map (fun u => sumList (V.map (fun v => if colDist2 V u v then ((K : Nat) : Q) else 0)))) -
        (sumList (V.map (fun u => sumList (V.map (fun v => if colDist2 V u v then ((cellDeg V u : Nat) : Q) else 0)))) +
         sumList (V.map (fun u => sumList (V.map (fun v => if colDist2 V u v then ((cellDeg V v : Nat) : Q) else 0))))) := by
      rw [← sumList_add, ← sumList_sub]
      apply sumList_map_congr; intro u hu
      rw [← sumList_add, ← sumList_sub]
      apply sumList_map_congr; intro v hv
      exact hsplit u hu v hv
    rw [hstep1]
    -- Swap indices in the third sum using `colDist2_comm`!
    have hthird : sumList (V.map (fun u => sumList (V.map (fun v =>
          if colDist2 V u v then ((cellDeg V v : Nat) : Q) else 0)))) =
        sumList (V.map (fun u => sumList (V.map (fun v =>
          if colDist2 V u v then ((cellDeg V u : Nat) : Q) else 0)))) := by
      rw [sumList_swap]
      apply sumList_map_congr; intro v _
      apply sumList_map_congr; intro u _
      rw [colDist2_comm]
    rw [hthird]
    have hKsum : sumList (V.map (fun u => sumList (V.map (fun v => if colDist2 V u v then ((K : Nat) : Q) else 0)))) =
        sumList (V.map (fun u => ((K : Nat) : Q) * ((colDeg V u : Nat) : Q))) :=
      sumList_map_congr (fun u _ => hsum_const u ((K : Nat) : Q))
    have hdsum : sumList (V.map (fun u => sumList (V.map (fun v => if colDist2 V u v then ((cellDeg V u : Nat) : Q) else 0)))) =
        sumList (V.map (fun u => ((cellDeg V u : Nat) : Q) * ((colDeg V u : Nat) : Q))) :=
      sumList_map_congr (fun u _ => hsum_const u ((cellDeg V u : Nat) : Q))
    rw [hKsum, hdsum, ← sumList_add, ← sumList_sub]
    apply sumList_map_congr; intro u _
    have hu4 := cellDeg_le_4 hV u
    have hadd : (K - 2 * cellDeg V u) + (cellDeg V u + cellDeg V u) = K := by omega
    have hq : ((K - 2 * cellDeg V u : Nat) : Q) + (((cellDeg V u : Nat) : Q) + ((cellDeg V u : Nat) : Q)) = ((K : Nat) : Q) := by
      rw [← Q.natCast_add, ← Q.natCast_add, hadd]
    rw [Q.natCast_mul, ← hq]; domino_ring
  -- Show BOTH `pillar2X1 n3 n4 ≤ sum x_u` and `pillar2X2 n3 n4 ≤ sum x_u`
  apply pillar2X_le_of_both
  · -- Branch 1: `X1 = (2*n3 + 2*n4) / 9 = (8*n3 + 8*n4) / 36`
    have hinv36 : (0 : Q) ≤ Q.inv ((36 : Nat) : Q) := (Q.inv_pos (Q.natCast_pos (by omega : 0 < 36))).1
    have hlow : sumList (V.map (fun u => sumList (V.map (fun v =>
          if colDist2 V u v then ((10 - cellDeg V u - cellDeg V v : Nat) : Q) * Q.inv ((36 : Nat) : Q) else 0)))) ≤
        sumList (V.map (xVal V)) := by
      apply sumList_le_sumList; intro u hu
      apply sumList_le_sumList; intro v hv
      cases colDist2 V u v
      · exact Q.le_refl 0
      · exact inv_ab_bound_36 (hdeg_pos u hu) (cellDeg_le_4 hV u) (hdeg_pos v hv) (cellDeg_le_4 hV v)
    have hfac : sumList (V.map (fun u => sumList (V.map (fun v =>
          if colDist2 V u v then ((10 - cellDeg V u - cellDeg V v : Nat) : Q) * Q.inv ((36 : Nat) : Q) else 0)))) =
        Q.inv ((36 : Nat) : Q) * sumList (V.map (fun u => ((colDeg V u * (10 - 2 * cellDeg V u) : Nat) : Q))) := by
      rw [← hdouble 10 (by omega), ← sumList_mul_left, List.map_map]
      apply sumList_map_congr; intro u _
      dsimp only [Function.comp_apply]
      rw [← sumList_mul_left, List.map_map]
      apply sumList_map_congr; intro v _
      dsimp only [Function.comp_apply]
      cases colDist2 V u v
      · simp only [Bool.false_eq_true, ↓reduceIte]; domino_ring
      · simp only [↓reduceIte]; domino_ring
    rw [hfac, ← sumNat_cast_Q] at hlow
    -- Nat inequality: `8 * n3 + 8 * n4 ≤ sumNat (V.map (fun u => colDeg V u * (10 - 2 * cellDeg V u)))`
    have hnat_bound : 8 * n3 + 8 * n4 ≤ sumNat (V.map (fun u => colDeg V u * (10 - 2 * cellDeg V u))) := by
      have hpt : ∀ u ∈ V, 4 * colDeg V u ≤ colDeg V u * (10 - 2 * cellDeg V u) + (if cellDeg V u = 4 then 8 else 0) := by
        intro u _
        have hd := cellDeg_le_4 hV u
        have hc := colDeg_le_cellDeg hV u
        by_cases h4 : cellDeg V u = 4
        · simp [h4]; omega
        · simp [h4]; have : 2 ≤ 10 - 2 * cellDeg V u := by omega
          have : 4 ≤ 10 - 2 * cellDeg V u := by omega
          have hm := Nat.mul_le_mul_left (colDeg V u) this
          simpa [Nat.mul_comm] using hm
      have hsum_le : ∀ (L : List Cell) (f g : Cell → Nat), (∀ w ∈ L, f w ≤ g w) →
          sumNat (L.map f) ≤ sumNat (L.map g) := by
        intro L f g hfg
        induction L with
        | nil => exact Nat.le_refl 0
        | cons a as ih =>
          simp only [List.map_cons, sumNat_cons]
          have := hfg a (by simp); have := ih (fun w hw => hfg w (List.mem_cons_of_mem a hw)); omega
      have htot := hsum_le V (fun u => 4 * colDeg V u)
        (fun u => colDeg V u * (10 - 2 * cellDeg V u) + (if cellDeg V u = 4 then 8 else 0)) hpt
      rw [sumNat_add] at htot
      have h4sum : sumNat (V.map (fun u => 4 * colDeg V u)) = 4 * sumNat (V.map (colDeg V)) := by
        have hgen : ∀ (L : List Cell) (f : Cell → Nat),
            sumNat (L.map (fun u => 4 * f u)) = 4 * sumNat (L.map f) := by
          intro L f
          induction L with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, sumNat_cons, ih]; omega
        exact hgen V (colDeg V)
      have h8n4 : sumNat (V.map (fun u => if cellDeg V u = 4 then 8 else 0)) = 8 * n4 := by
        have hsc : ∀ (L : List Cell) (p : Cell → Bool),
            sumNat (L.map (fun w => if p w then 8 else 0)) = 8 * L.countP p := by
          intro L p; induction L with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, sumNat_cons, List.countP_cons, ih]; cases p a <;> simp <;> omega
        simpa [n4, decide_eq_true_eq] using hsc V (fun u => decide (cellDeg V u = 4))
      rw [h4sum, h8n4] at htot
      omega
    have hq_b := Q.mul_le_mul_of_nonneg_left ((Q.natCast_le_iff _ _).mpr hnat_bound) hinv36
    have hx1_eq : pillar2X1 n3 n4 = Q.inv ((36 : Nat) : Q) * ((8 * n3 + 8 * n4 : Nat) : Q) := by
      unfold pillar2X1
      have h4 : ((4 : Nat) : Q) * Q.inv ((36 : Nat) : Q) = Q.inv ((9 : Nat) : Q) := by
        have h36 : ((4 : Nat) : Q) * ((9 : Nat) : Q) = ((36 : Nat) : Q) := by rw [← Q.natCast_mul]
        calc ((4 : Nat) : Q) * Q.inv ((36 : Nat) : Q)
            = ((4 : Nat) : Q) * Q.inv ((36 : Nat) : Q) * (((9 : Nat) : Q) * Q.inv ((9 : Nat) : Q)) := by
                rw [Q.mul_inv_cancel _ (Q.ne_zero_of_pos (Q.natCast_pos (by omega : 0 < 9)))]; domino_ring
          _ = (((4 : Nat) : Q) * ((9 : Nat) : Q)) * Q.inv ((36 : Nat) : Q) * Q.inv ((9 : Nat) : Q) := by domino_ring
          _ = (((36 : Nat) : Q) * Q.inv ((36 : Nat) : Q)) * Q.inv ((9 : Nat) : Q) := by rw [h36]
          _ = 1 * Q.inv ((9 : Nat) : Q) := by rw [Q.mul_inv_cancel _ (Q.ne_zero_of_pos (Q.natCast_pos (by omega : 0 < 36)))]
          _ = Q.inv ((9 : Nat) : Q) := by domino_ring
      rw [show 8 * n3 + 8 * n4 = 4 * (2 * n3 + 2 * n4) by omega, Q.natCast_mul]
      calc ((2 * n3 + 2 * n4 : Nat) : Q) * Q.inv ((9 : Nat) : Q)
          = ((2 * n3 + 2 * n4 : Nat) : Q) * (((4 : Nat) : Q) * Q.inv ((36 : Nat) : Q)) := by rw [h4]
        _ = Q.inv ((36 : Nat) : Q) * (((4 : Nat) : Q) * ((2 * n3 + 2 * n4 : Nat) : Q)) := by domino_ring
    rw [hx1_eq]
    exact Q.le_trans hq_b hlow
  · -- Branch 2: `X2 = (5*n3 + 6*n4) / 24 = (10*n3 + 12*n4) / 48`
    have hinv48 : (0 : Q) ≤ Q.inv ((48 : Nat) : Q) := (Q.inv_pos (Q.natCast_pos (by omega : 0 < 48))).1
    have hlow : sumList (V.map (fun u => sumList (V.map (fun v =>
          if colDist2 V u v then ((11 - cellDeg V u - cellDeg V v : Nat) : Q) * Q.inv ((48 : Nat) : Q) else 0)))) ≤
        sumList (V.map (xVal V)) := by
      apply sumList_le_sumList; intro u hu
      apply sumList_le_sumList; intro v hv
      cases colDist2 V u v
      · exact Q.le_refl 0
      · exact inv_ab_bound_48 (hdeg_pos u hu) (cellDeg_le_4 hV u) (hdeg_pos v hv) (cellDeg_le_4 hV v)
    have hfac : sumList (V.map (fun u => sumList (V.map (fun v =>
          if colDist2 V u v then ((11 - cellDeg V u - cellDeg V v : Nat) : Q) * Q.inv ((48 : Nat) : Q) else 0)))) =
        Q.inv ((48 : Nat) : Q) * sumList (V.map (fun u => ((colDeg V u * (11 - 2 * cellDeg V u) : Nat) : Q))) := by
      rw [← hdouble 11 (by omega), ← sumList_mul_left, List.map_map]
      apply sumList_map_congr; intro u _
      dsimp only [Function.comp_apply]
      rw [← sumList_mul_left, List.map_map]
      apply sumList_map_congr; intro v _
      dsimp only [Function.comp_apply]
      cases colDist2 V u v
      · simp only [Bool.false_eq_true, ↓reduceIte]; domino_ring
      · simp only [↓reduceIte]; domino_ring
    rw [hfac, ← sumNat_cast_Q] at hlow
    have hnat_bound : 10 * n3 + 12 * n4 ≤ sumNat (V.map (fun u => colDeg V u * (11 - 2 * cellDeg V u))) := by
      have hpt : ∀ u ∈ V, 5 * colDeg V u ≤ colDeg V u * (11 - 2 * cellDeg V u) + (if cellDeg V u = 4 then 8 else 0) := by
        intro u _
        have hd := cellDeg_le_4 hV u
        have hc := colDeg_le_cellDeg hV u
        by_cases h4 : cellDeg V u = 4
        · simp [h4]; omega
        · simp [h4]; have : 5 ≤ 11 - 2 * cellDeg V u := by omega
          have hm := Nat.mul_le_mul_left (colDeg V u) this
          simpa [Nat.mul_comm] using hm
      have hsum_le : ∀ (L : List Cell) (f g : Cell → Nat), (∀ w ∈ L, f w ≤ g w) →
          sumNat (L.map f) ≤ sumNat (L.map g) := by
        intro L f g hfg
        induction L with
        | nil => exact Nat.le_refl 0
        | cons a as ih =>
          simp only [List.map_cons, sumNat_cons]
          have := hfg a (by simp); have := ih (fun w hw => hfg w (List.mem_cons_of_mem a hw)); omega
      have htot := hsum_le V (fun u => 5 * colDeg V u)
        (fun u => colDeg V u * (11 - 2 * cellDeg V u) + (if cellDeg V u = 4 then 8 else 0)) hpt
      rw [sumNat_add] at htot
      have h5sum : sumNat (V.map (fun u => 5 * colDeg V u)) = 5 * sumNat (V.map (colDeg V)) := by
        have hgen : ∀ (L : List Cell) (f : Cell → Nat),
            sumNat (L.map (fun u => 5 * f u)) = 5 * sumNat (L.map f) := by
          intro L f
          induction L with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, sumNat_cons, ih]; omega
        exact hgen V (colDeg V)
      have h8n4 : sumNat (V.map (fun u => if cellDeg V u = 4 then 8 else 0)) = 8 * n4 := by
        have hsc : ∀ (L : List Cell) (p : Cell → Bool),
            sumNat (L.map (fun w => if p w then 8 else 0)) = 8 * L.countP p := by
          intro L p; induction L with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, sumNat_cons, List.countP_cons, ih]; cases p a <;> simp <;> omega
        simpa [n4, decide_eq_true_eq] using hsc V (fun u => decide (cellDeg V u = 4))
      rw [h5sum, h8n4] at htot
      omega
    have hq_b := Q.mul_le_mul_of_nonneg_left ((Q.natCast_le_iff _ _).mpr hnat_bound) hinv48
    have hx2_eq : pillar2X2 n3 n4 = Q.inv ((48 : Nat) : Q) * ((10 * n3 + 12 * n4 : Nat) : Q) := by
      unfold pillar2X2
      have h2 : ((2 : Nat) : Q) * Q.inv ((48 : Nat) : Q) = Q.inv ((24 : Nat) : Q) := by
        have h48 : ((2 : Nat) : Q) * ((24 : Nat) : Q) = ((48 : Nat) : Q) := by rw [← Q.natCast_mul]
        calc ((2 : Nat) : Q) * Q.inv ((48 : Nat) : Q)
            = ((2 : Nat) : Q) * Q.inv ((48 : Nat) : Q) * (((24 : Nat) : Q) * Q.inv ((24 : Nat) : Q)) := by
                rw [Q.mul_inv_cancel _ (Q.ne_zero_of_pos (Q.natCast_pos (by omega : 0 < 24)))]; domino_ring
          _ = (((2 : Nat) : Q) * ((24 : Nat) : Q)) * Q.inv ((48 : Nat) : Q) * Q.inv ((24 : Nat) : Q) := by domino_ring
          _ = (((48 : Nat) : Q) * Q.inv ((48 : Nat) : Q)) * Q.inv ((24 : Nat) : Q) := by rw [h48]
          _ = 1 * Q.inv ((24 : Nat) : Q) := by rw [Q.mul_inv_cancel _ (Q.ne_zero_of_pos (Q.natCast_pos (by omega : 0 < 48)))]
          _ = Q.inv ((24 : Nat) : Q) := by domino_ring
      rw [show 10 * n3 + 12 * n4 = 2 * (5 * n3 + 6 * n4) by omega, Q.natCast_mul]
      calc ((5 * n3 + 6 * n4 : Nat) : Q) * Q.inv ((24 : Nat) : Q)
          = ((5 * n3 + 6 * n4 : Nat) : Q) * (((2 : Nat) : Q) * Q.inv ((48 : Nat) : Q)) := by rw [h2]
        _ = Q.inv ((48 : Nat) : Q) * (((2 : Nat) : Q) * ((5 * n3 + 6 * n4 : Nat) : Q)) := by domino_ring
    rw [hx2_eq]
    exact Q.le_trans hq_b hlow

/-! ## Section 4: 4-Color Gram Matrix Decomposition & Schur Bound -/

def isEvenRow (p : Cell) : Bool := p.1 % 2 == 0
def isColorA (p : Cell) : Bool := (p.1 + p.2) % 4 == 0 || (p.1 + p.2) % 4 == 1

theorem kasteleynEntry_comm (V : List Cell) (p q : Cell) :
    kasteleynEntry V p q = kasteleynEntry V q p := by
  unfold kasteleynEntry
  rw [adjacent_comm p q]
  cases h : adjacent q p
  · rfl
  · simp only [↓reduceIte, edgeOfCells_comm h]

theorem kasteleynEntry_sq_of_adj (V : List Cell) {p q : Cell} (h : adjacent p q = true) :
    kasteleynEntry V p q * kasteleynEntry V p q = 1 := by
  simp only [kasteleynEntry, h, ↓reduceIte, bitSign_sq]

set_option maxHeartbeats 2000000 in
/-- Geometry of two distinct cells of the same checkerboard color AND same row parity:
    they share a common grid neighbor iff they are collinear at distance 2 (with unique midpoint!). -/
theorem same_parity_common_neighbor {p q w : Cell}
    (hne : p ≠ q)
    (hcol : (p.1 + p.2) % 2 = (q.1 + q.2) % 2)
    (hrow : p.1 % 2 = q.1 % 2)
    (hpw : adjacent p w = true) (hqw : adjacent q w = true) :
    (q = rightCell (rightCell p) ∧ w = rightCell p) ∨
    (q = leftCell (leftCell p) ∧ w = leftCell p) ∨
    (q = upCell (upCell p) ∧ w = upCell p) ∨
    (q = downCell (downCell p) ∧ w = downCell p) := by
  simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpw hqw
  have hne' : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    apply Classical.byContradiction; intro h
    exact hne (Prod.ext (by omega) (by omega))
  simp only [rightCell, leftCell, upCell, downCell, Prod.ext_iff]
  rcases hpw with ⟨hrp, hcp | hcp⟩ | ⟨hcp, hrp | hrp⟩ <;>
    rcases hqw with ⟨hrq, hcq | hcq⟩ | ⟨hcq, hrq | hrq⟩ <;> omega

theorem colDist2_flips_isColorA {V : List Cell} {p q : Cell} (h : colDist2 V p q = true) :
    isColorA p ≠ isColorA q := by
  simp only [colDist2, Bool.or_eq_true, decide_eq_true_eq, rightCell, leftCell, upCell, downCell, Prod.ext_iff] at h
  intro heq
  cases hp : isColorA p <;> cases hq : isColorA q
  · simp only [isColorA, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp hq; omega
  · rw [hp, hq] at heq; contradiction
  · rw [hp, hq] at heq; contradiction
  · simp only [isColorA, Bool.or_eq_true, beq_iff_eq] at hp hq; omega

theorem colDist2_preserves_color_and_row {V : List Cell} {p q : Cell} (h : colDist2 V p q = true) :
    isBlack p = isBlack q ∧ isEvenRow p = isEvenRow q := by
  simp only [colDist2, Bool.or_eq_true, decide_eq_true_eq, rightCell, leftCell, upCell, downCell, Prod.ext_iff] at h
  constructor <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [isBlack, isEvenRow, beq_iff_eq] <;> omega

/-- General partition of a `Nodup` list `L` by predicate `pred` into an explicit permutation of `Fin L.length`,
    yielding Fischer's inequality `det M ≤ det (submat L₁) * det (submat L₂)`. -/
theorem fischer_list_partition {L : List Cell} (hL : L.Nodup) (pred : Cell → Bool)
    (M : Matrix L.length L.length) (hpd : Matrix.PositiveDefinite M) :
    let L₁ := L.filter pred
    let L₂ := L.filter (fun p => !pred p)
    let findIdx (x : Cell) (hx : x ∈ L) : Fin L.length :=
      ⟨Classical.choose (List.mem_iff_getElem.mp hx), (Classical.choose_spec (List.mem_iff_getElem.mp hx)).1⟩
    let M₁ : Matrix L₁.length L₁.length := fun i j =>
      M (findIdx L₁[i.val] (List.mem_filter.mp (List.getElem_mem _)).1)
        (findIdx L₁[j.val] (List.mem_filter.mp (List.getElem_mem _)).1)
    let M₂ : Matrix L₂.length L₂.length := fun i j =>
      M (findIdx L₂[i.val] (List.mem_filter.mp (List.getElem_mem _)).1)
        (findIdx L₂[j.val] (List.mem_filter.mp (List.getElem_mem _)).1)
    Matrix.PositiveDefinite M₁ ∧ Matrix.PositiveDefinite M₂ ∧
    Matrix.det M ≤ Matrix.det M₁ * Matrix.det M₂ := by
  intro L₁ L₂ findIdx M₁ M₂
  have hfind_spec : ∀ (x : Cell) (hx : x ∈ L), L[(findIdx x hx).val] = x :=
    fun x hx => (Classical.choose_spec (List.mem_iff_getElem.mp hx)).2
  have hfind_inj : ∀ {x y : Cell} (hx : x ∈ L) (hy : y ∈ L), findIdx x hx = findIdx y hy → x = y := by
    intro x y hx hy heq
    rw [← hfind_spec x hx, ← hfind_spec y hy, heq]
  have hfind_congr : ∀ {x y : Cell} {hx : x ∈ L} {hy : y ∈ L}, x = y → findIdx x hx = findIdx y hy := by
    intro x y hx hy h; subst h; rfl
  have hperm : L.Perm (L₁ ++ L₂) := perm_filter_split L pred
  have hlen : L₁.length + L₂.length = L.length := by
    have := hperm.length_eq; rw [List.length_append] at this; exact this.symm
  have h12_nod : (L₁ ++ L₂).Nodup := hperm.nodup_iff.mp hL
  -- Map `Fin (L₁.length + L₂.length) → Fin L.length` sending index `k` in `L₁ ++ L₂` to its index in `L`.
  let emb : Fin (L₁.length + L₂.length) → Fin L.length := fun i =>
    findIdx ((L₁ ++ L₂)[i.val]'(by rw [List.length_append]; exact i.isLt))
      (hperm.mem_iff.mpr (List.getElem_mem _))
  have hemb_inj : ∀ a b, emb a = emb b → a = b := by
    intro a b hab
    have hxa : (L₁ ++ L₂)[a.val]'(by rw [List.length_append]; exact a.isLt) ∈ L :=
      hperm.mem_iff.mpr (List.getElem_mem _)
    have hxb : (L₁ ++ L₂)[b.val]'(by rw [List.length_append]; exact b.isLt) ∈ L :=
      hperm.mem_iff.mpr (List.getElem_mem _)
    have hcell := hfind_inj hxa hxb hab
    exact Fin.ext (getElem_inj_p2 h12_nod (by rw [List.length_append]; exact a.isLt)
      (by rw [List.length_append]; exact b.isLt) hcell)
  let M' : Matrix (L₁.length + L₂.length) (L₁.length + L₂.length) := fun i j => M (emb i) (emb j)
  have hpd' : Matrix.PositiveDefinite M' := Matrix.pd_submatrix hpd emb hemb_inj
  -- Prove `det M' = det M` via `det_permCongr`!
  have hdet_eq : Matrix.det M' = Matrix.det M := by
    have hcast : ∀ (n1 n2 : Nat) (heq : n1 = n2) (A : Matrix n1 n1),
        Matrix.det (fun i j : Fin n2 => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = Matrix.det A := by
      intro n1 n2 heq A; subst heq; rfl
    let σ : Fin L.length → Fin L.length := fun i => emb ⟨i.val, by omega⟩
    -- Construct left inverse `τ` of `σ` via `List.mem_iff_getElem` on `L₁ ++ L₂`!
    let τ : Fin L.length → Fin L.length := fun j =>
      let hmem : L[j.val] ∈ L₁ ++ L₂ := hperm.mem_iff.mp (List.getElem_mem _)
      ⟨Classical.choose (List.mem_iff_getElem.mp hmem),
        Nat.lt_of_lt_of_eq (Classical.choose_spec (List.mem_iff_getElem.mp hmem)).1
          (by rw [List.length_append, hlen])⟩
    have hτσ : ∀ i : Fin L.length, τ (σ i) = i := by
      intro i
      have hmem : L[(σ i).val] ∈ L₁ ++ L₂ := hperm.mem_iff.mp (List.getElem_mem _)
      have hspec : (L₁ ++ L₂)[(τ (σ i)).val]'(by rw [List.length_append]; have := (τ (σ i)).isLt; omega) = L[(σ i).val] :=
        (Classical.choose_spec (List.mem_iff_getElem.mp hmem)).2
      have hσ_cell : L[(σ i).val] = (L₁ ++ L₂)[i.val]'(by rw [List.length_append]; omega) :=
        hfind_spec _ (hperm.mem_iff.mpr (List.getElem_mem _))
      rw [hσ_cell] at hspec
      exact Fin.ext (getElem_inj_p2 h12_nod (by rw [List.length_append]; have := (τ (σ i)).isLt; omega)
        (by rw [List.length_append]; omega) hspec)
    have hM'c : Matrix.det M' = Matrix.det (fun i j : Fin L.length => M (σ i) (σ j)) :=
      (hcast (L₁.length + L₂.length) L.length hlen M').symm
    rw [hM'c, Matrix.det_permCongr M σ τ hτσ]
  have hcongrM : ∀ {a b c d : Fin L.length}, a = c → b = d → M a b = M c d := by
    intro a b c d hac hbd; rw [hac, hbd]
  have hM1_eq : (fun i j : Fin L₁.length => M' ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = M₁ := by
    funext i j
    dsimp only [M', M₁, emb]
    apply hcongrM
    · exact hfind_congr
        (hx := hperm.mem_iff.mpr (List.getElem_mem (l := L₁ ++ L₂) (n := i.val) (by rw [List.length_append]; omega)))
        (hy := (List.mem_filter.mp (List.getElem_mem (l := L₁) i.isLt)).1)
        (List.getElem_append_left i.isLt)
    · exact hfind_congr
        (hx := hperm.mem_iff.mpr (List.getElem_mem (l := L₁ ++ L₂) (n := j.val) (by rw [List.length_append]; omega)))
        (hy := (List.mem_filter.mp (List.getElem_mem (l := L₁) j.isLt)).1)
        (List.getElem_append_left j.isLt)
  have hM2_eq : (fun i j : Fin L₂.length => M' ⟨L₁.length + i.val, by omega⟩ ⟨L₁.length + j.val, by omega⟩) = M₂ := by
    funext i j
    dsimp only [M', M₂, emb]
    apply hcongrM
    · exact hfind_congr
        (hx := hperm.mem_iff.mpr (List.getElem_mem (l := L₁ ++ L₂) (n := L₁.length + i.val) (by rw [List.length_append]; omega)))
        (hy := (List.mem_filter.mp (List.getElem_mem (l := L₂) i.isLt)).1)
        (by rw [List.getElem_append_right (by omega)]; simp only [Nat.add_sub_cancel_left])
    · exact hfind_congr
        (hx := hperm.mem_iff.mpr (List.getElem_mem (l := L₁ ++ L₂) (n := L₁.length + j.val) (by rw [List.length_append]; omega)))
        (hy := (List.mem_filter.mp (List.getElem_mem (l := L₂) j.isLt)).1)
        (by rw [List.getElem_append_right (by omega)]; simp only [Nat.add_sub_cancel_left])
  have hpd1 : Matrix.PositiveDefinite M₁ := by
    rw [← hM1_eq]
    exact Matrix.pd_submatrix hpd' (fun i => ⟨i.val, by omega⟩) (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
  have hpd2 : Matrix.PositiveDefinite M₂ := by
    rw [← hM2_eq]
    exact Matrix.pd_submatrix hpd' (fun i => ⟨L₁.length + i.val, by omega⟩) (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  have hf := Matrix.fischer_ineq L₁.length L₂.length M' hpd'
  rw [hdet_eq, hM1_eq, hM2_eq] at hf
  exact ⟨hpd1, hpd2, hf⟩

/-- Exact Gram entry evaluation for a monochromatic list `L₁` against opposite-color list `L₂`:
    - Diagonal `(i, i)` equals `cellDeg V L₁[i]`.
    - Off-diagonal `(i, j)` for same-row-parity cells has square `1` if `colDist2 V L₁[i] L₁[j]`, else `0`. -/
theorem gram_entries_monochromatic {V L₁ L₂ : List Cell}
    (hV : V.Nodup) (hL₁ : L₁.Nodup) (hL₂ : L₂.Nodup)
    (_hsub₁ : ∀ x ∈ L₁, x ∈ V) (hsub₂ : ∀ y ∈ L₂, y ∈ V)
    (hnb : ∀ x ∈ L₁, ∀ y ∈ V, adjacent x y = true → y ∈ L₂)
    (hsame_color : ∀ x ∈ L₁, ∀ y ∈ L₁, (x.1 + x.2) % 2 = (y.1 + y.2) % 2) :
    let K : Matrix L₁.length L₂.length := fun i j => kasteleynEntry V L₁[i.val] L₂[j.val]
    let G : Matrix L₁.length L₁.length := Matrix.mul K (Matrix.transpose K)
    (∀ i : Fin L₁.length, G i i = ((cellDeg V L₁[i.val] : Nat) : Q)) ∧
    (∀ i₁ i₂ : Fin L₁.length, i₁ ≠ i₂ →
      L₁[i₁.val].1 % 2 = L₁[i₂.val].1 % 2 →
      (colDist2 V L₁[i₁.val] L₁[i₂.val] = false → G i₁ i₂ = 0) ∧
      (colDist2 V L₁[i₁.val] L₁[i₂.val] = true → G i₁ i₂ * G i₁ i₂ = 1)) := by
  intro K G
  constructor
  · intro i
    change Matrix.sum (fun j : Fin L₂.length => kasteleynEntry V L₁[i.val] L₂[j.val] * kasteleynEntry V L₁[i.val] L₂[j.val]) =
      ((cellDeg V L₁[i.val] : Nat) : Q)
    rw [matrix_sum_list L₂ (fun y => kasteleynEntry V L₁[i.val] y * kasteleynEntry V L₁[i.val] y)]
    have hcongr : sumList (L₂.map (fun y => kasteleynEntry V L₁[i.val] y * kasteleynEntry V L₁[i.val] y)) =
        sumList (L₂.map (fun y => (((if adjacent L₁[i.val] y then 1 else 0 : Nat)) : Q))) := by
      apply sumList_map_congr; intro y _
      cases h : adjacent L₁[i.val] y
      · simp only [kasteleynEntry, h, Bool.false_eq_true, ↓reduceIte]; change (0 : Q) * 0 = 0; domino_ring
      · simp only [kasteleynEntry, h, ↓reduceIte, bitSign_sq]; rfl
    rw [hcongr, ← sumNat_cast_Q, sumNat_countP, List.countP_eq_length_filter]
    congr 1
    have hperm : (L₂.filter (adjacent L₁[i.val])).Perm (V.filter (adjacent L₁[i.val])) := by
      apply perm_of_nodup_mem_iff_p2 (hL₂.filter _) (hV.filter _)
      intro y
      simp only [List.mem_filter]
      exact ⟨fun ⟨hy2, hadj⟩ => ⟨hsub₂ y hy2, hadj⟩,
             fun ⟨hyV, hadj⟩ => ⟨hnb L₁[i.val] (List.getElem_mem _) y hyV hadj, hadj⟩⟩
    exact hperm.length_eq
  · intro i₁ i₂ hne hrow
    let p := L₁[i₁.val]
    let q := L₁[i₂.val]
    have hpq_ne : p ≠ q := fun h => hne (Fin.ext (getElem_inj_p2 hL₁ i₁.isLt i₂.isLt h))
    have hcol := hsame_color p (List.getElem_mem _) q (List.getElem_mem _)
    change (colDist2 V p q = false → Matrix.sum (fun j : Fin L₂.length =>
        kasteleynEntry V p L₂[j.val] * kasteleynEntry V q L₂[j.val]) = 0) ∧
      (colDist2 V p q = true →
        Matrix.sum (fun j : Fin L₂.length => kasteleynEntry V p L₂[j.val] * kasteleynEntry V q L₂[j.val]) *
        Matrix.sum (fun j : Fin L₂.length => kasteleynEntry V p L₂[j.val] * kasteleynEntry V q L₂[j.val]) = 1)
    constructor
    · intro hcd_f
      apply Matrix.sum_eq_zero_of_eq_zero
      intro j
      by_cases hpj : adjacent p L₂[j.val] = true
      · by_cases hqj : adjacent q L₂[j.val] = true
        · exfalso
          have hmid := same_parity_common_neighbor hpq_ne hcol hrow hpj hqj
          have hjV : L₂[j.val] ∈ V := hsub₂ _ (List.getElem_mem _)
          have hcd_t : colDist2 V p q = true := by
            simp only [colDist2, Bool.or_eq_true, decide_eq_true_eq]
            rcases hmid with ⟨hqe, hwe⟩ | ⟨hqe, hwe⟩ | ⟨hqe, hwe⟩ | ⟨hqe, hwe⟩
            · left; left; left; exact ⟨hqe, hwe ▸ hjV⟩
            · left; left; right; exact ⟨hqe, hwe ▸ hjV⟩
            · left; right; exact ⟨hqe, hwe ▸ hjV⟩
            · right; exact ⟨hqe, hwe ▸ hjV⟩
          rw [hcd_t] at hcd_f; contradiction
        · have hqj' : adjacent q L₂[j.val] = false := by cases h : adjacent q L₂[j.val] <;> simp_all
          simp [kasteleynEntry, hqj']; domino_ring
      · have hpj' : adjacent p L₂[j.val] = false := by cases h : adjacent p L₂[j.val] <;> simp_all
        simp [kasteleynEntry, hpj']; domino_ring
    · intro hcd_t
      -- Find the unique midpoint `w₀ ∈ L₂` adjacent to both `p` and `q`
      have hex_mid : ∃ w₀ ∈ L₂, adjacent p w₀ = true ∧ adjacent q w₀ = true ∧
          ∀ w, adjacent p w = true → adjacent q w = true → w = w₀ := by
        simp only [colDist2, Bool.or_eq_true, decide_eq_true_eq] at hcd_t
        rcases hcd_t with ((⟨hqe, hwV⟩ | ⟨hqe, hwV⟩) | ⟨hqe, hwV⟩) | ⟨hqe, hwV⟩
        · have hp1 : adjacent p (rightCell p) = true := by
            simp [adjacent, Cell.row, Cell.col, rightCell]
          have hq1 : adjacent q (rightCell p) = true := by
            rw [hqe]; simp [adjacent, Cell.row, Cell.col, rightCell] <;> omega
          refine ⟨rightCell p, hnb p (List.getElem_mem _) _ hwV hp1, hp1, hq1, fun w hpw hqw => ?_⟩
          rcases same_parity_common_neighbor hpq_ne hcol hrow hpw hqw with ⟨_, hw⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
          · exact hw
          · rw [hqe] at hbad; simp [rightCell, leftCell, Prod.mk.injEq] at hbad; omega
          · rw [hqe] at hbad; simp [rightCell, upCell, Prod.mk.injEq] at hbad; omega
          · rw [hqe] at hbad; simp [rightCell, downCell, Prod.mk.injEq] at hbad; omega
        · have hp1 : adjacent p (leftCell p) = true := by
            simp [adjacent, Cell.row, Cell.col, leftCell] <;> omega
          have hq1 : adjacent q (leftCell p) = true := by
            rw [hqe]; simp [adjacent, Cell.row, Cell.col, leftCell] <;> omega
          refine ⟨leftCell p, hnb p (List.getElem_mem _) _ hwV hp1, hp1, hq1, fun w hpw hqw => ?_⟩
          rcases same_parity_common_neighbor hpq_ne hcol hrow hpw hqw with ⟨hbad, _⟩ | ⟨_, hw⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
          · rw [hqe] at hbad; simp [rightCell, leftCell, Prod.mk.injEq] at hbad; omega
          · exact hw
          · rw [hqe] at hbad; simp [leftCell, upCell, Prod.mk.injEq] at hbad; omega
          · rw [hqe] at hbad; simp [leftCell, downCell, Prod.mk.injEq] at hbad; omega
        · have hp1 : adjacent p (upCell p) = true := by
            simp [adjacent, Cell.row, Cell.col, upCell]
          have hq1 : adjacent q (upCell p) = true := by
            rw [hqe]; simp [adjacent, Cell.row, Cell.col, upCell] <;> omega
          refine ⟨upCell p, hnb p (List.getElem_mem _) _ hwV hp1, hp1, hq1, fun w hpw hqw => ?_⟩
          rcases same_parity_common_neighbor hpq_ne hcol hrow hpw hqw with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, hw⟩ | ⟨hbad, _⟩
          · rw [hqe] at hbad; simp [rightCell, upCell, Prod.mk.injEq] at hbad; omega
          · rw [hqe] at hbad; simp [leftCell, upCell, Prod.mk.injEq] at hbad; omega
          · exact hw
          · rw [hqe] at hbad; simp [upCell, downCell, Prod.mk.injEq] at hbad; omega
        · have hp1 : adjacent p (downCell p) = true := by
            simp [adjacent, Cell.row, Cell.col, downCell] <;> omega
          have hq1 : adjacent q (downCell p) = true := by
            rw [hqe]; simp [adjacent, Cell.row, Cell.col, downCell] <;> omega
          refine ⟨downCell p, hnb p (List.getElem_mem _) _ hwV hp1, hp1, hq1, fun w hpw hqw => ?_⟩
          rcases same_parity_common_neighbor hpq_ne hcol hrow hpw hqw with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, hw⟩
          · rw [hqe] at hbad; simp [rightCell, downCell, Prod.mk.injEq] at hbad; omega
          · rw [hqe] at hbad; simp [leftCell, downCell, Prod.mk.injEq] at hbad; omega
          · rw [hqe] at hbad; simp [upCell, downCell, Prod.mk.injEq] at hbad; omega
          · exact hw
      obtain ⟨w₀, hw₀L, hpw₀, hqw₀, huniq⟩ := hex_mid
      obtain ⟨j0, hj0, hw0_eq⟩ := List.mem_iff_getElem.mp hw₀L
      let jf : Fin L₂.length := ⟨j0, hj0⟩
      have hsingle : Matrix.sum (fun j : Fin L₂.length => kasteleynEntry V p L₂[j.val] * kasteleynEntry V q L₂[j.val]) =
          kasteleynEntry V p w₀ * kasteleynEntry V q w₀ := by
        have hcongr : (fun j : Fin L₂.length => kasteleynEntry V p L₂[j.val] * kasteleynEntry V q L₂[j.val]) =
            (fun j : Fin L₂.length => if j = jf then kasteleynEntry V p w₀ * kasteleynEntry V q w₀ else 0) := by
          funext j
          by_cases hj : j = jf
          · subst hj; simp [jf, hw0_eq]
          · rw [if_neg hj]
            by_cases hpj : adjacent p L₂[j.val] = true
            · by_cases hqj : adjacent q L₂[j.val] = true
              · exfalso
                have heqw := huniq L₂[j.val] hpj hqj
                rw [← hw0_eq] at heqw
                exact hj (Fin.ext (getElem_inj_p2 hL₂ j.isLt hj0 heqw))
              · have hqj' : adjacent q L₂[j.val] = false := by cases h : adjacent q L₂[j.val] <;> simp_all
                simp [kasteleynEntry, hqj']; domino_ring
            · have hpj' : adjacent p L₂[j.val] = false := by cases h : adjacent p L₂[j.val] <;> simp_all
              simp [kasteleynEntry, hpj']; domino_ring
        rw [hcongr, Matrix.sum_ite_eq jf (fun _ => kasteleynEntry V p w₀ * kasteleynEntry V q w₀)]
      rw [hsingle]
      have h1 := kasteleynEntry_sq_of_adj V hpw₀
      have h2 := kasteleynEntry_sq_of_adj V hqw₀
      generalize kasteleynEntry V p w₀ = a at h1 ⊢
      generalize kasteleynEntry V q w₀ = b at h2 ⊢
      calc (a * b) * (a * b) = (a * a) * (b * b) := by domino_ring
        _ = 1 * 1 := by rw [h1, h2]
        _ = 1 := by domino_ring

/-- One-block bipartite Schur bound on a same-color, same-row-parity sublist `S` of `L₁`. -/
theorem same_row_block_sq_bound {V L₁ L₂ : List Cell}
    (hV : V.Nodup) (hL₁ : L₁.Nodup) (hL₂ : L₂.Nodup)
    (hsub₁ : ∀ x ∈ L₁, x ∈ V) (hsub₂ : ∀ y ∈ L₂, y ∈ V)
    (hnb : ∀ x ∈ L₁, ∀ y ∈ V, adjacent x y = true → y ∈ L₂)
    (hsame_color : ∀ x ∈ L₁, ∀ y ∈ L₁, (x.1 + x.2) % 2 = (y.1 + y.2) % 2)
    (hcomplete_color : ∀ x ∈ L₁, ∀ y ∈ V, isBlack x = isBlack y → y ∈ L₁)
    (predRow : Cell → Bool)
    (hpredRow_eq : ∀ x y, predRow x = true → predRow y = true → x.1 % 2 = y.1 % 2)
    (hpredRow_col2 : ∀ x y, predRow x = true → colDist2 V x y = true → predRow y = true) :
    let K : Matrix L₁.length L₂.length := fun i j => kasteleynEntry V L₁[i.val] L₂[j.val]
    let G : Matrix L₁.length L₁.length := Matrix.mul K (Matrix.transpose K)
    let S := L₁.filter predRow
    let findIdx (x : Cell) (hx : x ∈ L₁) : Fin L₁.length :=
      ⟨Classical.choose (List.mem_iff_getElem.mp hx), (Classical.choose_spec (List.mem_iff_getElem.mp hx)).1⟩
    let M_S : Matrix S.length S.length := fun i j =>
      G (findIdx S[i.val] (List.mem_filter.mp (List.getElem_mem _)).1)
        (findIdx S[j.val] (List.mem_filter.mp (List.getElem_mem _)).1)
    Matrix.PositiveDefinite M_S →
    (∀ u ∈ S, (0 : Q) < 1 - xVal V u) ∧
    Matrix.det M_S * Matrix.det M_S ≤
      (prodList (S.map (fun u => ((cellDeg V u : Nat) : Q))) *
       prodList (S.map (fun u => ((cellDeg V u : Nat) : Q)))) *
      prodList (S.map (fun u => 1 - xVal V u)) := by
  intro K G S findIdx M_S hpdS
  have hS_nod : S.Nodup := hL₁.filter predRow
  have hfind_spec : ∀ (x : Cell) (hx : x ∈ L₁), L₁[(findIdx x hx).val] = x :=
    fun x hx => (Classical.choose_spec (List.mem_iff_getElem.mp hx)).2
  have hfind_inj : ∀ {x y : Cell} (hx : x ∈ L₁) (hy : y ∈ L₁), findIdx x hx = findIdx y hy → x = y := by
    intro x y hx hy heq; rw [← hfind_spec x hx, ← hfind_spec y hy, heq]
  obtain ⟨hG_diag, hG_off⟩ := gram_entries_monochromatic hV hL₁ hL₂ hsub₁ hsub₂ hnb hsame_color
  -- Partition `S` into `S_A := S.filter isColorA` and `S_C := S.filter (!isColorA)`
  let S_A := S.filter isColorA
  let S_C := S.filter (fun p => !isColorA p)
  have hperm_S : S.Perm (S_A ++ S_C) := perm_filter_split S isColorA
  have hlen_S : S_A.length + S_C.length = S.length := by
    have := hperm_S.length_eq; rw [List.length_append] at this; exact this.symm
  have hAC_nod : (S_A ++ S_C).Nodup := hperm_S.nodup_iff.mp hS_nod
  let findS (x : Cell) (hx : x ∈ S) : Fin S.length :=
    ⟨Classical.choose (List.mem_iff_getElem.mp hx), (Classical.choose_spec (List.mem_iff_getElem.mp hx)).1⟩
  have hfindS_spec : ∀ (x : Cell) (hx : x ∈ S), S[(findS x hx).val] = x :=
    fun x hx => (Classical.choose_spec (List.mem_iff_getElem.mp hx)).2
  let emb : Fin (S_A.length + S_C.length) → Fin S.length := fun i =>
    findS ((S_A ++ S_C)[i.val]'(by rw [List.length_append]; exact i.isLt))
      (hperm_S.mem_iff.mpr (List.getElem_mem _))
  have hemb_cell : ∀ i : Fin (S_A.length + S_C.length),
      S[(emb i).val] = (S_A ++ S_C)[i.val]'(by rw [List.length_append]; exact i.isLt) :=
    fun i => hfindS_spec ((S_A ++ S_C)[i.val]'(by rw [List.length_append]; exact i.isLt))
      (hperm_S.mem_iff.mpr (List.getElem_mem _))
  have hemb_inj : ∀ a b, emb a = emb b → a = b := by
    intro a b hab
    have h1 : S[(emb a).val] = S[(emb b).val] :=
      congrArg (fun k : Fin S.length => S[k.val]) hab
    rw [hemb_cell a, hemb_cell b] at h1
    exact Fin.ext (getElem_inj_p2 hAC_nod (by rw [List.length_append]; exact a.isLt)
      (by rw [List.length_append]; exact b.isLt) h1)
  let M' : Matrix (S_A.length + S_C.length) (S_A.length + S_C.length) := fun i j => M_S (emb i) (emb j)
  have hpd' : Matrix.PositiveDefinite M' := Matrix.pd_submatrix hpdS emb hemb_inj
  have hdet_eq : Matrix.det M' = Matrix.det M_S := by
    have hcast : ∀ (n1 n2 : Nat) (heq : n1 = n2) (A : Matrix n1 n1),
        Matrix.det (fun i j : Fin n2 => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = Matrix.det A := by
      intro n1 n2 heq A; subst heq; rfl
    let σ : Fin S.length → Fin S.length := fun i => emb ⟨i.val, by omega⟩
    let τ : Fin S.length → Fin S.length := fun j =>
      let hmem : S[j.val] ∈ S_A ++ S_C := hperm_S.mem_iff.mp (List.getElem_mem _)
      ⟨Classical.choose (List.mem_iff_getElem.mp hmem),
        Nat.lt_of_lt_of_eq (Classical.choose_spec (List.mem_iff_getElem.mp hmem)).1
          (by rw [List.length_append, hlen_S])⟩
    have hτσ : ∀ i : Fin S.length, τ (σ i) = i := by
      intro i
      have hmem : S[(σ i).val] ∈ S_A ++ S_C := hperm_S.mem_iff.mp (List.getElem_mem _)
      have hspec : (S_A ++ S_C)[(τ (σ i)).val]'(by rw [List.length_append]; have := (τ (σ i)).isLt; omega) = S[(σ i).val] :=
        (Classical.choose_spec (List.mem_iff_getElem.mp hmem)).2
      rw [hemb_cell ⟨i.val, by omega⟩] at hspec
      exact Fin.ext (getElem_inj_p2 hAC_nod (by rw [List.length_append]; have := (τ (σ i)).isLt; omega)
        (by rw [List.length_append]; omega) hspec)
    have hM'c : Matrix.det M' = Matrix.det (fun i j : Fin S.length => M_S (σ i) (σ j)) :=
      (hcast (S_A.length + S_C.length) S.length hlen_S M').symm
    rw [hM'c, Matrix.det_permCongr M_S σ τ hτσ]
  -- Entry properties of `M'`
  have hM'_diag : ∀ u : Fin (S_A.length + S_C.length),
      M' u u = ((cellDeg V ((S_A ++ S_C)[u.val]'(by rw [List.length_append]; exact u.isLt)) : Nat) : Q) := by
    intro u
    have huS : S[(emb u).val] ∈ S :=
      List.getElem_mem (l := S) (n := (emb u).val) (emb u).isLt
    have huL : S[(emb u).val] ∈ L₁ := (List.mem_filter.mp huS).1
    calc
      M' u u = ((cellDeg V L₁[(findIdx S[(emb u).val] huL).val] : Nat) : Q) :=
        hG_diag (findIdx S[(emb u).val] huL)
      _ = _ := by rw [hfind_spec S[(emb u).val] huL, hemb_cell u]
  have hM'_off : ∀ u v : Fin (S_A.length + S_C.length), u ≠ v →
      (colDist2 V ((S_A ++ S_C)[u.val]'(by rw [List.length_append]; exact u.isLt))
                  ((S_A ++ S_C)[v.val]'(by rw [List.length_append]; exact v.isLt)) = false → M' u v = 0) ∧
      (colDist2 V ((S_A ++ S_C)[u.val]'(by rw [List.length_append]; exact u.isLt))
                  ((S_A ++ S_C)[v.val]'(by rw [List.length_append]; exact v.isLt)) = true → M' u v * M' u v = 1) := by
    intro u v huv
    have huS : S[(emb u).val] ∈ S :=
      List.getElem_mem (l := S) (n := (emb u).val) (emb u).isLt
    have hvS : S[(emb v).val] ∈ S :=
      List.getElem_mem (l := S) (n := (emb v).val) (emb v).isLt
    have huL : S[(emb u).val] ∈ L₁ := (List.mem_filter.mp huS).1
    have hvL : S[(emb v).val] ∈ L₁ := (List.mem_filter.mp hvS).1
    let fu := findIdx S[(emb u).val] huL
    let fv := findIdx S[(emb v).val] hvL
    have hfuS : L₁[fu.val] = S[(emb u).val] := hfind_spec S[(emb u).val] huL
    have hfvS : L₁[fv.val] = S[(emb v).val] := hfind_spec S[(emb v).val] hvL
    have hfu_eq : L₁[fu.val] = (S_A ++ S_C)[u.val]'(by rw [List.length_append]; exact u.isLt) :=
      hfuS.trans (hemb_cell u)
    have hfv_eq : L₁[fv.val] = (S_A ++ S_C)[v.val]'(by rw [List.length_append]; exact v.isLt) :=
      hfvS.trans (hemb_cell v)
    have hfne : fu ≠ fv := by
      intro h
      have hcell := hfind_inj huL hvL h
      rw [hemb_cell u, hemb_cell v] at hcell
      exact huv (Fin.ext (getElem_inj_p2 hAC_nod (by rw [List.length_append]; exact u.isLt)
        (by rw [List.length_append]; exact v.isLt) hcell))
    have hrow : L₁[fu.val].1 % 2 = L₁[fv.val].1 % 2 := by
      rw [hfuS, hfvS]
      exact hpredRow_eq _ _ (List.mem_filter.mp huS).2 (List.mem_filter.mp hvS).2
    have hoff := hG_off fu fv hfne hrow
    simp only [hfu_eq, hfv_eq] at hoff
    exact hoff
  -- Both diagonal blocks `S_A` and `S_C` are purely diagonal!
  have hdiag1 : ∀ i j : Fin S_A.length, i ≠ j → M' ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
    intro i j hij
    have hne' : (⟨i.val, by omega⟩ : Fin (S_A.length + S_C.length)) ≠ ⟨j.val, by omega⟩ :=
      fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
    apply (hM'_off _ _ hne').1
    cases hcd : colDist2 V ((S_A ++ S_C)[i.val]'(by rw [List.length_append]; omega))
                           ((S_A ++ S_C)[j.val]'(by rw [List.length_append]; omega))
    · rfl
    · exfalso
      have hflip := colDist2_flips_isColorA hcd
      rw [List.getElem_append_left i.isLt, List.getElem_append_left j.isLt] at hflip
      have hiA : isColorA S_A[i.val] = true := (List.mem_filter.mp (List.getElem_mem _)).2
      have hjA : isColorA S_A[j.val] = true := (List.mem_filter.mp (List.getElem_mem _)).2
      exact hflip (hiA.trans hjA.symm)
  have hdiag2 : ∀ i j : Fin S_C.length, i ≠ j →
      M' ⟨S_A.length + i.val, by omega⟩ ⟨S_A.length + j.val, by omega⟩ = 0 := by
    intro i j hij
    have hne' : (⟨S_A.length + i.val, by omega⟩ : Fin (S_A.length + S_C.length)) ≠ ⟨S_A.length + j.val, by omega⟩ :=
      fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    apply (hM'_off _ _ hne').1
    cases hcd : colDist2 V ((S_A ++ S_C)[S_A.length + i.val]'(by rw [List.length_append]; omega))
                           ((S_A ++ S_C)[S_A.length + j.val]'(by rw [List.length_append]; omega))
    · rfl
    · exfalso
      have hflip := colDist2_flips_isColorA hcd
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hflip
      simp only [Nat.add_sub_cancel_left] at hflip
      have hiC : isColorA S_C[i.val] = false := by
        have := (List.mem_filter.mp (List.getElem_mem (l := S_C) (n := i.val) i.isLt)).2
        simpa using this
      have hjC : isColorA S_C[j.val] = false := by
        have := (List.mem_filter.mp (List.getElem_mem (l := S_C) (n := j.val) j.isLt)).2
        simpa using this
      exact hflip (hiC.trans hjC.symm)
  -- Apply `Matrix.bipartite_block_sq_bound`!
  obtain ⟨hpos_M', hsq_M'⟩ := Matrix.bipartite_block_sq_bound S_A.length S_C.length M' hpd' hdiag1 hdiag2
  -- Show the matrix `x u` equals our board `xVal V ((S_A ++ S_C)[u])`!
  have hx_eq : ∀ u : Fin (S_A.length + S_C.length),
      Matrix.sum (fun v : Fin (S_A.length + S_C.length) =>
        if v = u then 0 else M' u v * M' u v * Q.inv (M' u u) * Q.inv (M' v v)) =
      xVal V ((S_A ++ S_C)[u.val]'(by rw [List.length_append]; exact u.isLt)) := by
    intro u
    let cu := (S_A ++ S_C)[u.val]'(by rw [List.length_append]; exact u.isLt)
    have hcu_S : cu ∈ S := hperm_S.mem_iff.mpr (List.getElem_mem _)
    have hcu_L1 : cu ∈ L₁ := (List.mem_filter.mp hcu_S).1
    have hcu_row : predRow cu = true := (List.mem_filter.mp hcu_S).2
    have hlen_ac : (S_A ++ S_C).length = S_A.length + S_C.length := List.length_append
    have hcast_sum : Matrix.sum (fun v : Fin (S_A.length + S_C.length) =>
          if v = u then 0 else M' u v * M' u v * Q.inv (M' u u) * Q.inv (M' v v)) =
        sumList ((S_A ++ S_C).map (fun cv =>
          if colDist2 V cu cv then Q.inv ((cellDeg V cu : Nat) : Q) * Q.inv ((cellDeg V cv : Nat) : Q) else 0)) := by
      rw [← matrix_sum_list (S_A ++ S_C)]
      have hsc : ∀ (n1 n2 : Nat) (heq : n1 = n2) (f : Fin n1 → Q) (g : Fin n2 → Q),
          (∀ i : Fin n1, f i = g ⟨i.val, heq ▸ i.isLt⟩) → Matrix.sum f = Matrix.sum g := by
        intro n1 n2 heq f g hfg; subst heq; exact Matrix.sum_congr hfg
      apply hsc (S_A.length + S_C.length) (S_A ++ S_C).length hlen_ac.symm
      intro v
      by_cases hvu : v = u
      · subst hvu
        rw [if_pos rfl]
        have hself : colDist2 V cu cu = false := by
          generalize cu = x
          apply Bool.eq_false_iff.mpr
          intro hcd_self
          simp only [colDist2, Bool.or_eq_true, decide_eq_true_eq, rightCell, leftCell, upCell, downCell, Prod.ext_iff] at hcd_self
          omega
        change (0 : Q) = if colDist2 V cu cu then _ else 0
        rw [hself]; rfl
      · rw [if_neg hvu, hM'_diag u, hM'_diag v]
        have huv : u ≠ v := Ne.symm hvu
        cases hcd : colDist2 V cu ((S_A ++ S_C)[v.val]'(by rw [List.length_append]; exact v.isLt))
        · rw [(hM'_off u v huv).1 hcd]
          simp only [Bool.false_eq_true, ↓reduceIte, Q.zero_mul]
        · rw [(hM'_off u v huv).2 hcd]
          simp only [↓reduceIte, Q.mul_comm (1 : Q), Q.mul_one] <;> rfl
    rw [hcast_sum]
    -- Extend sum from `S_A ++ S_C` (perm `S`) to all `V`: every `cv ∈ V \ S` has `colDist2 V cu cv = false`!
    unfold xVal
    have hV_split : V.Perm (S ++ V.filter (fun cv => decide (cv ∉ S))) := by
      apply perm_of_nodup_mem_iff_p2 hV
      · have hdisj : ∀ x, x ∈ S → x ∉ V.filter (fun cv => decide (cv ∉ S)) := by
          intro x hx1 hx2; exact of_decide_eq_true (List.mem_filter.mp hx2).2 hx1
        -- Inline nodup_append
        have haux : ∀ (a b : List Cell), a.Nodup → b.Nodup → (∀ x, x ∈ a → x ∉ b) → (a ++ b).Nodup := by
          intro a b ha hb hd
          induction a with
          | nil => exact hb
          | cons z zs ih =>
            rcases List.nodup_cons.mp ha with ⟨hz, hzs⟩
            exact List.nodup_cons.mpr ⟨fun hm => by
              rcases List.mem_append.mp hm with h1 | h2
              · exact hz h1
              · exact hd z (by simp) h2,
              ih hzs (fun x hx => hd x (List.mem_cons_of_mem z hx))⟩
        exact haux S _ hS_nod (hV.filter _) hdisj
      · intro x
        simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
        constructor
        · intro hxV
          by_cases hxS : x ∈ S
          · exact Or.inl hxS
          · exact Or.inr ⟨hxV, hxS⟩
        · rintro (hxS | ⟨hxV, _⟩)
          · exact hsub₁ x (List.mem_filter.mp hxS).1
          · exact hxV
    conv =>
      rhs
      rw [sumList_perm (hV_split.map _), List.map_append, sumList_append]
    have hrest_z : sumList ((V.filter (fun cv => decide (cv ∉ S))).map (fun cv =>
        if colDist2 V cu cv then Q.inv ((cellDeg V cu : Nat) : Q) * Q.inv ((cellDeg V cv : Nat) : Q) else 0)) = 0 := by
      have hz : ∀ cv ∈ V.filter (fun cv => decide (cv ∉ S)),
          (if colDist2 V cu cv then Q.inv ((cellDeg V cu : Nat) : Q) * Q.inv ((cellDeg V cv : Nat) : Q) else 0) = 0 := by
        intro cv hcv
        rcases List.mem_filter.mp hcv with ⟨hcvV, hnotS⟩
        have hnotS' : cv ∉ S := of_decide_eq_true hnotS
        cases hcd : colDist2 V cu cv
        · rfl
        · exfalso
          have ⟨hbl, _⟩ := colDist2_preserves_color_and_row hcd
          have hcv_L1 : cv ∈ L₁ := hcomplete_color cu hcu_L1 cv hcvV hbl
          have hcv_row : predRow cv = true := hpredRow_col2 cu cv hcu_row hcd
          exact hnotS' (List.mem_filter.mpr ⟨hcv_L1, hcv_row⟩)
      rw [sumList_map_congr hz, sumList_map_const]; domino_ring
    rw [hrest_z, sumList_perm (hperm_S.symm.map _), Q.add_zero]
  -- Package positivity and squared determinant bound!
  constructor
  · intro u hu
    have hu_ac : u ∈ S_A ++ S_C := hperm_S.mem_iff.mp hu
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu_ac
    let uf : Fin (S_A.length + S_C.length) := ⟨idx, by rw [List.length_append] at hidx; exact hidx⟩
    have hp := hpos_M' uf
    dsimp only at hp
    rw [hx_eq uf] at hp
    exact hp
  · rw [hdet_eq] at hsq_M'
    have hdp_eq : Matrix.diagProduct M' = prodList (S.map (fun u => ((cellDeg V u : Nat) : Q))) := by
      unfold Matrix.diagProduct
      have h1 : Matrix.prod (fun u : Fin (S_A.length + S_C.length) => M' u u) =
          prodList ((S_A ++ S_C).map (fun u => ((cellDeg V u : Nat) : Q))) := by
        rw [← matrix_prod_list (S_A ++ S_C)]
        have hpc : ∀ (n1 n2 : Nat) (heq : n1 = n2) (f : Fin n1 → Q) (g : Fin n2 → Q),
            (∀ i : Fin n1, f i = g ⟨i.val, heq ▸ i.isLt⟩) → Matrix.prod f = Matrix.prod g := by
          intro n1 n2 heq f g hfg; subst heq; exact Matrix.prod_congr hfg
        exact hpc (S_A.length + S_C.length) (S_A ++ S_C).length List.length_append.symm _ _ hM'_diag
      rw [h1, prodList_perm (hperm_S.symm.map _)]
    have hpx_eq : Matrix.prod (fun u : Fin (S_A.length + S_C.length) =>
          1 - Matrix.sum (fun v : Fin (S_A.length + S_C.length) =>
            if v = u then 0 else M' u v * M' u v * Q.inv (M' u u) * Q.inv (M' v v))) =
        prodList (S.map (fun u => 1 - xVal V u)) := by
      have h1 : Matrix.prod (fun u : Fin (S_A.length + S_C.length) =>
            1 - Matrix.sum (fun v : Fin (S_A.length + S_C.length) =>
              if v = u then 0 else M' u v * M' u v * Q.inv (M' u u) * Q.inv (M' v v))) =
          prodList ((S_A ++ S_C).map (fun u => 1 - xVal V u)) := by
        rw [← matrix_prod_list (S_A ++ S_C)]
        have hpc : ∀ (n1 n2 : Nat) (heq : n1 = n2) (f : Fin n1 → Q) (g : Fin n2 → Q),
            (∀ i : Fin n1, f i = g ⟨i.val, heq ▸ i.isLt⟩) → Matrix.prod f = Matrix.prod g := by
          intro n1 n2 heq f g hfg; subst heq; exact Matrix.prod_congr hfg
        exact hpc (S_A.length + S_C.length) (S_A ++ S_C).length List.length_append.symm _ _ (fun u => by rw [hx_eq u])
      rw [h1, prodList_perm (hperm_S.symm.map _)]
    rwa [hdp_eq, hpx_eq] at hsq_M'

/-- Full two-row-parity Gram matrix bound on one color class `L₁` (black or white). -/
theorem color_class_gram_sq_bound {V L₁ L₂ : List Cell}
    (hV : V.Nodup) (hL₁ : L₁.Nodup) (hL₂ : L₂.Nodup)
    (hsub₁ : ∀ x ∈ L₁, x ∈ V) (hsub₂ : ∀ y ∈ L₂, y ∈ V)
    (hnb : ∀ x ∈ L₁, ∀ y ∈ V, adjacent x y = true → y ∈ L₂)
    (hsame_color : ∀ x ∈ L₁, ∀ y ∈ L₁, (x.1 + x.2) % 2 = (y.1 + y.2) % 2)
    (hcomplete_color : ∀ x ∈ L₁, ∀ y ∈ V, isBlack x = isBlack y → y ∈ L₁) :
    let K : Matrix L₁.length L₂.length := fun i j => kasteleynEntry V L₁[i.val] L₂[j.val]
    let G : Matrix L₁.length L₁.length := Matrix.mul K (Matrix.transpose K)
    Matrix.PositiveDefinite G →
    (∀ u ∈ L₁, (0 : Q) < 1 - xVal V u) ∧
    Matrix.det G * Matrix.det G ≤
      (prodList (L₁.map (fun u => ((cellDeg V u : Nat) : Q))) *
       prodList (L₁.map (fun u => ((cellDeg V u : Nat) : Q)))) *
      prodList (L₁.map (fun u => 1 - xVal V u)) := by
  intro K G hpdG
  obtain ⟨hpd0, hpd1, hfisch⟩ := fischer_list_partition hL₁ isEvenRow G hpdG
  obtain ⟨hpos0, hsq0⟩ := same_row_block_sq_bound hV hL₁ hL₂ hsub₁ hsub₂ hnb hsame_color hcomplete_color
    isEvenRow
    (fun x y hx hy => by simp only [isEvenRow, beq_iff_eq] at hx hy; rw [hx, hy])
    (fun x y hx hcd => by rw [← (colDist2_preserves_color_and_row hcd).2]; exact hx)
    hpd0
  obtain ⟨hpos1, hsq1⟩ := same_row_block_sq_bound hV hL₁ hL₂ hsub₁ hsub₂ hnb hsame_color hcomplete_color
    (fun p => !isEvenRow p)
    (fun x y hx hy => by
      simp only [isEvenRow, Bool.not_eq_true', beq_eq_false_iff_ne] at hx hy; omega)
    (fun x y hx hcd => by dsimp only at hx ⊢; rw [← (colDist2_preserves_color_and_row hcd).2]; exact hx)
    hpd1
  have hperm := perm_filter_split L₁ isEvenRow
  constructor
  · intro u hu
    rcases List.mem_append.mp (hperm.mem_iff.mp hu) with h0 | h1
    · exact hpos0 u h0
    · exact hpos1 u h1
  · have hdetG_pos := Matrix.pd_det_pos hpdG
    have hdet0_pos := Matrix.pd_det_pos hpd0
    have hdet1_pos := Matrix.pd_det_pos hpd1
    have hprod_pos := Q.mul_nonneg hdet0_pos.1 hdet1_pos.1
    have hsq_fisch := Q.mul_le_mul hfisch hfisch hdetG_pos.1 hprod_pos
    have hsq_rearrange (a b : Q) : (a * b) * (a * b) = (a * a) * (b * b) := by
      domino_ring
    rw [hsq_rearrange] at hsq_fisch
    have hrhs0_nn : (0 : Q) ≤ (prodList ((L₁.filter isEvenRow).map (fun u => ((cellDeg V u : Nat) : Q))) *
        prodList ((L₁.filter isEvenRow).map (fun u => ((cellDeg V u : Nat) : Q)))) *
        prodList ((L₁.filter isEvenRow).map (fun u => 1 - xVal V u)) :=
      Q.mul_nonneg (Q.mul_nonneg (prodList_nonneg (fun _ h => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp h; exact Q.natCast_nonneg _))
        (prodList_nonneg (fun _ h => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp h; exact Q.natCast_nonneg _)))
        (prodList_nonneg (fun _ h => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact (hpos0 u hu).1))
    have hmul01 := Q.mul_le_mul hsq0 hsq1 (Q.mul_nonneg hdet1_pos.1 hdet1_pos.1) hrhs0_nn
    have hstep := Q.le_trans hsq_fisch hmul01
    have hd_perm : prodList (L₁.map (fun u => ((cellDeg V u : Nat) : Q))) =
        prodList ((L₁.filter isEvenRow).map (fun u => ((cellDeg V u : Nat) : Q))) *
        prodList ((L₁.filter (fun p => !isEvenRow p)).map (fun u => ((cellDeg V u : Nat) : Q))) := by
      rw [prodList_perm (hperm.map _), List.map_append, prodList_append]
    have hx_perm : prodList (L₁.map (fun u => 1 - xVal V u)) =
        prodList ((L₁.filter isEvenRow).map (fun u => 1 - xVal V u)) *
        prodList ((L₁.filter (fun p => !isEvenRow p)).map (fun u => 1 - xVal V u)) := by
      rw [prodList_perm (hperm.map _), List.map_append, prodList_append]
    rw [hd_perm, hx_perm]
    generalize prodList ((L₁.filter isEvenRow).map (fun u => ((cellDeg V u : Nat) : Q))) = d0 at hstep ⊢
    generalize prodList ((L₁.filter (fun p => !isEvenRow p)).map (fun u => ((cellDeg V u : Nat) : Q))) = d1 at hstep ⊢
    generalize prodList ((L₁.filter isEvenRow).map (fun u => 1 - xVal V u)) = x0 at hstep ⊢
    generalize prodList ((L₁.filter (fun p => !isEvenRow p)).map (fun u => 1 - xVal V u)) = x1 at hstep ⊢
    have heq : (d0 * d0 * x0) * (d1 * d1 * x1) = (d0 * d1 * (d0 * d1)) * (x0 * x1) := by domino_ring
    rwa [heq] at hstep

/-! ## Section 5: Degree-product identity & Pillar 2 main theorems -/

theorem deg_prod_sq_eq {V : List Cell} (hV : V.Nodup)
    (hpos : ∀ u ∈ V, 1 ≤ cellDeg V u) :
    let n2 := V.countP (fun u => decide (cellDeg V u = 2))
    let n3 := V.countP (fun u => decide (cellDeg V u = 3))
    let n4 := V.countP (fun u => decide (cellDeg V u = 4))
    prodList (V.map (fun u => ((cellDeg V u : Nat) : Q))) *
    prodList (V.map (fun u => ((cellDeg V u : Nat) : Q))) =
      ((2 : Nat) : Q) ^ (2 * n2) * ((3 : Nat) : Q) ^ (2 * n3) * ((4 : Nat) : Q) ^ (2 * n4) := by
  have h1 : ∀ (L : List Cell), (∀ u ∈ L, 1 ≤ cellDeg V u ∧ cellDeg V u ≤ 4) →
      prodList (L.map (fun u => ((cellDeg V u : Nat) : Q))) =
        ((2 : Nat) : Q) ^ (L.countP (fun u => decide (cellDeg V u = 2))) *
        ((3 : Nat) : Q) ^ (L.countP (fun u => decide (cellDeg V u = 3))) *
        ((4 : Nat) : Q) ^ (L.countP (fun u => decide (cellDeg V u = 4))) := by
    intro L
    induction L with
    | nil => intro _; simp only [List.map_nil, prodList_nil, List.countP_nil]; change (1 : Q) = 1 * 1 * 1; domino_ring
    | cons u us ih =>
      intro hlu
      have ⟨hu1, hu4⟩ := hlu u (by simp)
      have htail := ih (fun w hw => hlu w (List.mem_cons_of_mem u hw))
      simp only [List.map_cons, prodList_cons, List.countP_cons, htail, Q.pow_add_eq]
      generalize ((2 : Nat) : Q) ^ (us.countP (fun x => decide (cellDeg V x = 2))) = a
      generalize ((3 : Nat) : Q) ^ (us.countP (fun x => decide (cellDeg V x = 3))) = b
      generalize ((4 : Nat) : Q) ^ (us.countP (fun x => decide (cellDeg V x = 4))) = c
      have hcases : cellDeg V u = 1 ∨ cellDeg V u = 2 ∨ cellDeg V u = 3 ∨ cellDeg V u = 4 := by omega
      rcases hcases with hd | hd | hd | hd
      · simp only [hd]
        change (1 : Q) * (a * b * c) = (a * 1) * (b * 1) * (c * 1)
        domino_ring
      · simp only [hd]
        change (2 : Q) * (a * b * c) = (a * 2) * (b * 1) * (c * 1)
        domino_ring
      · simp only [hd]
        change (3 : Q) * (a * b * c) = (a * 1) * (b * 3) * (c * 1)
        domino_ring
      · simp only [hd]
        change (4 : Q) * (a * b * c) = (a * 1) * (b * 1) * (c * 4)
        domino_ring
  intro n2 n3 n4
  rw [h1 V (fun u hu => ⟨hpos u hu, cellDeg_le_4 hV u⟩)]
  rw [show 2 * n2 = n2 + n2 by omega, show 2 * n3 = n3 + n3 by omega, show 2 * n4 = n4 + n4 by omega,
      Q.pow_add_eq, Q.pow_add_eq, Q.pow_add_eq]
  generalize ((2 : Nat) : Q) ^ n2 = a
  generalize ((3 : Nat) : Q) ^ n3 = b
  generalize ((4 : Nat) : Q) ^ n4 = c
  domino_ring

theorem degree_counts_identities {V : List Cell} (hV : V.Nodup)
    (hpos : ∀ u ∈ V, 1 ≤ cellDeg V u) :
    let n1 := V.countP (fun u => decide (cellDeg V u = 1))
    let n2 := V.countP (fun u => decide (cellDeg V u = 2))
    let n3 := V.countP (fun u => decide (cellDeg V u = 3))
    let n4 := V.countP (fun u => decide (cellDeg V u = 4))
    n1 + n2 + n3 + n4 = V.length ∧
    n1 + 2 * n2 + 3 * n3 + 4 * n4 = 2 * edgeCount V := by
  intro n1 n2 n3 n4
  have haux : ∀ (L : List Cell), (∀ u ∈ L, 1 ≤ cellDeg V u ∧ cellDeg V u ≤ 4) →
      L.countP (fun u => decide (cellDeg V u = 1)) +
      L.countP (fun u => decide (cellDeg V u = 2)) +
      L.countP (fun u => decide (cellDeg V u = 3)) +
      L.countP (fun u => decide (cellDeg V u = 4)) = L.length ∧
      L.countP (fun u => decide (cellDeg V u = 1)) +
      2 * L.countP (fun u => decide (cellDeg V u = 2)) +
      3 * L.countP (fun u => decide (cellDeg V u = 3)) +
      4 * L.countP (fun u => decide (cellDeg V u = 4)) = sumNat (L.map (cellDeg V)) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons u us ih =>
      intro hlu
      have ⟨hu1, hu4⟩ := hlu u (by simp)
      have ⟨hs, hd⟩ := ih (fun w hw => hlu w (List.mem_cons_of_mem u hw))
      simp only [List.countP_cons, List.length_cons, List.map_cons, sumNat_cons]
      have hc : cellDeg V u = 1 ∨ cellDeg V u = 2 ∨ cellDeg V u = 3 ∨ cellDeg V u = 4 := by omega
      rcases hc with h | h | h | h <;> simp [h] <;> omega
  have ⟨hs, hd⟩ := haux V (fun u hu => ⟨hpos u hu, cellDeg_le_4 hV u⟩)
  rw [sum_cellDeg_eq_two_edgeCount hV] at hd
  exact ⟨hs, hd⟩

/-- **Pillar 2 Main Theorem**: Any canonically sorted 32-cell grid board (connected or not,
    with arbitrary holes) with `edgeCount cells ≤ 46` has `TilingCount cells ≤ 1894`. -/
theorem pillar2_low_edge_bound {cells : List Cell}
    (hs : cells.Pairwise (fun a b => cellLt a b = true))
    (hlen : cells.length = 32)
    (hedge : edgeCount cells ≤ 46) :
    TilingCount cells ≤ 1894 := by
  by_cases ht0 : TilingCount cells = 0
  · omega
  · have ht_pos : 0 < TilingCount cells := by omega
    have hV : cells.Nodup := hs.imp (fun h => cellLt_ne h)
    have hm : (blackCells cells).length = (whiteCells cells).length := by
      apply Classical.byContradiction
      intro hne
      exact ht0 (tilingCount_eq_zero_of_unbalanced hs hne)
    let K := kasteleynMat cells hm
    have hdet_sq := kasteleyn_det_sq hs hm
    have hdet_nz := kasteleyn_det_ne_zero hs hm ht_pos
    let M_B := Matrix.mul K (Matrix.transpose K)
    let M_W := Matrix.mul (Matrix.transpose K) K
    have hpd_B : Matrix.PositiveDefinite M_B := Matrix.gram_left_pd hdet_nz
    have hpd_W : Matrix.PositiveDefinite M_W := Matrix.gram_right_pd hdet_nz
    have hdet_B : Matrix.det M_B = ((TilingCount cells : Nat) : Q) ^ 2 := by
      show Matrix.det (Matrix.mul (kasteleynMat cells hm) (Matrix.transpose (kasteleynMat cells hm))) = _
      rw [Matrix.det_gram_left, ← hdet_sq]
      generalize Matrix.det (kasteleynMat cells hm) = d
      domino_ring
    have hdet_W : Matrix.det M_W = ((TilingCount cells : Nat) : Q) ^ 2 := by
      show Matrix.det (Matrix.mul (Matrix.transpose (kasteleynMat cells hm)) (kasteleynMat cells hm)) = _
      rw [Matrix.det_gram_right, ← hdet_sq]
      generalize Matrix.det (kasteleynMat cells hm) = d
      domino_ring
    -- Apply `color_class_gram_sq_bound` to black cells `B` (using `M_B`)
    have hB_nod := blackCells_nodup hV
    have hW_nod := whiteCells_nodup hV
    have hB_sub : ∀ x ∈ blackCells cells, x ∈ cells := fun x hx => (List.mem_filter.mp hx).1
    have hW_sub : ∀ y ∈ whiteCells cells, y ∈ cells := fun y hy => (List.mem_filter.mp hy).1
    have hB_nb : ∀ x ∈ blackCells cells, ∀ y ∈ cells, adjacent x y = true → y ∈ whiteCells cells := by
      intro x hx y hy hadj
      have hxb := (List.mem_filter.mp hx).2
      exact List.mem_filter.mpr ⟨hy, by simp [isBlack_eq_false_of_adjacent_true hadj hxb]⟩
    have hW_nb : ∀ x ∈ whiteCells cells, ∀ y ∈ cells, adjacent x y = true → y ∈ blackCells cells := by
      intro x hx y hy hadj
      have hxw : isBlack x = false := by simpa using (List.mem_filter.mp hx).2
      exact List.mem_filter.mpr ⟨hy, isBlack_eq_true_of_adjacent_false hadj hxw⟩
    have hB_col : ∀ x ∈ blackCells cells, ∀ y ∈ blackCells cells, (x.1 + x.2) % 2 = (y.1 + y.2) % 2 := by
      intro x hx y hy
      have h1 := (List.mem_filter.mp hx).2; have h2 := (List.mem_filter.mp hy).2
      simp only [isBlack, beq_iff_eq] at h1 h2; omega
    have hW_col : ∀ x ∈ whiteCells cells, ∀ y ∈ whiteCells cells, (x.1 + x.2) % 2 = (y.1 + y.2) % 2 := by
      intro x hx y hy
      have h1 : isBlack x = false := by simpa using (List.mem_filter.mp hx).2
      have h2 : isBlack y = false := by simpa using (List.mem_filter.mp hy).2
      simp only [isBlack, beq_eq_false_iff_ne] at h1 h2; omega
    have hB_comp : ∀ x ∈ blackCells cells, ∀ y ∈ cells, isBlack x = isBlack y → y ∈ blackCells cells := by
      intro x hx y hy hxy
      exact List.mem_filter.mpr ⟨hy, hxy ▸ (List.mem_filter.mp hx).2⟩
    have hW_comp : ∀ x ∈ whiteCells cells, ∀ y ∈ cells, isBlack x = isBlack y → y ∈ whiteCells cells := by
      intro x hx y hy hxy
      exact List.mem_filter.mpr ⟨hy, by rw [← hxy]; exact (List.mem_filter.mp hx).2⟩
    -- Cast `M_B` to `(blackCells, whiteCells)` Gram matrix (definitionally equal up to `hm`)
    let K_B : Matrix (blackCells cells).length (whiteCells cells).length :=
      fun i j => kasteleynEntry cells (blackCells cells)[i.val] (whiteCells cells)[j.val]
    let G_B : Matrix (blackCells cells).length (blackCells cells).length := Matrix.mul K_B (Matrix.transpose K_B)
    have hGB_eq : G_B = M_B := by
      funext i₁ i₂
      change Matrix.sum (fun j : Fin (whiteCells cells).length =>
          kasteleynEntry cells (blackCells cells)[i₁.val] (whiteCells cells)[j.val] *
          kasteleynEntry cells (blackCells cells)[i₂.val] (whiteCells cells)[j.val]) =
        Matrix.sum (fun j : Fin (blackCells cells).length =>
          kasteleynEntry cells (blackCells cells)[i₁.val] ((whiteCells cells)[j.val]'(hm ▸ j.isLt)) *
          kasteleynEntry cells (blackCells cells)[i₂.val] ((whiteCells cells)[j.val]'(hm ▸ j.isLt)))
      have hsc : ∀ (n1 n2 : Nat) (heq : n1 = n2) (f : Fin n1 → Q) (g : Fin n2 → Q),
          (∀ j : Fin n1, f j = g ⟨j.val, heq ▸ j.isLt⟩) → Matrix.sum f = Matrix.sum g := by
        intro n1 n2 heq f g hfg; subst heq; exact Matrix.sum_congr hfg
      exact hsc _ _ hm.symm _ _ (fun _ => rfl)
    -- Cast `M_W` to `(whiteCells, blackCells)` Gram matrix
    let K_W : Matrix (whiteCells cells).length (blackCells cells).length :=
      fun i j => kasteleynEntry cells (whiteCells cells)[i.val] (blackCells cells)[j.val]
    let G_W : Matrix (whiteCells cells).length (whiteCells cells).length := Matrix.mul K_W (Matrix.transpose K_W)
    have hGW_eq : G_W = fun i j => M_W ⟨i.val, hm.symm ▸ i.isLt⟩ ⟨j.val, hm.symm ▸ j.isLt⟩ := by
      funext i₁ i₂
      change Matrix.sum (fun j : Fin (blackCells cells).length =>
          kasteleynEntry cells (whiteCells cells)[i₁.val] (blackCells cells)[j.val] *
          kasteleynEntry cells (whiteCells cells)[i₂.val] (blackCells cells)[j.val]) =
        Matrix.sum (fun j : Fin (blackCells cells).length =>
          kasteleynEntry cells (blackCells cells)[j.val] (whiteCells cells)[i₁.val] *
          kasteleynEntry cells (blackCells cells)[j.val] (whiteCells cells)[i₂.val])
      apply Matrix.sum_congr; intro j
      rw [kasteleynEntry_comm cells (whiteCells cells)[i₁.val],
          kasteleynEntry_comm cells (whiteCells cells)[i₂.val]]
    have hpd_GB : Matrix.PositiveDefinite G_B := hGB_eq ▸ hpd_B
    have hpd_GW : Matrix.PositiveDefinite G_W := by
      rw [hGW_eq]
      exact Matrix.pd_submatrix hpd_W (fun i => ⟨i.val, hm.symm ▸ i.isLt⟩)
        (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    have hdet_GW : Matrix.det G_W = ((TilingCount cells : Nat) : Q) ^ 2 := by
      rw [hGW_eq]
      have hcast : ∀ (n1 n2 : Nat) (heq : n1 = n2) (A : Matrix n1 n1),
          Matrix.det (fun i j : Fin n2 => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = Matrix.det A := by
        intro n1 n2 heq A; subst heq; rfl
      rw [hcast _ _ hm M_W, hdet_W]
    have hdet_GB : Matrix.det G_B = ((TilingCount cells : Nat) : Q) ^ 2 := by rw [hGB_eq, hdet_B]
    -- Apply `color_class_gram_sq_bound` to `B` and `W`!
    obtain ⟨hpos_B, hsq_B⟩ := color_class_gram_sq_bound hV hB_nod hW_nod hB_sub hW_sub hB_nb hB_col hB_comp hpd_GB
    obtain ⟨hpos_W, hsq_W⟩ := color_class_gram_sq_bound hV hW_nod hB_nod hW_sub hB_sub hW_nb hW_col hW_comp hpd_GW
    -- Deduce `1 ≤ cellDeg cells u` for all `u ∈ cells` from positive-definiteness of `G_B`, `G_W`
    have hdeg_pos : ∀ u ∈ cells, 1 ≤ cellDeg cells u := by
      intro u hu
      have hperm := perm_black_append_white cells
      rcases List.mem_append.mp (hperm.mem_iff.mp hu) with huB | huW
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huB
        have hdiag_pos := Matrix.pd_diag_pos hpd_GB ⟨i, hi⟩
        have hdiag_eq := (gram_entries_monochromatic hV hB_nod hW_nod hB_sub hW_sub hB_nb hB_col).1 ⟨i, hi⟩
        have hpos' : (0 : Q) < ((cellDeg cells (blackCells cells)[i] : Nat) : Q) :=
          Eq.mp (congrArg (fun t => (0 : Q) < t) hdiag_eq) hdiag_pos
        have hlt := (Q.natCast_lt_iff 0 (cellDeg cells (blackCells cells)[i])).mp hpos'
        omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huW
        have hdiag_pos := Matrix.pd_diag_pos hpd_GW ⟨i, hi⟩
        have hdiag_eq := (gram_entries_monochromatic hV hW_nod hB_nod hW_sub hB_sub hW_nb hW_col).1 ⟨i, hi⟩
        have hpos' : (0 : Q) < ((cellDeg cells (whiteCells cells)[i] : Nat) : Q) :=
          Eq.mp (congrArg (fun t => (0 : Q) < t) hdiag_eq) hdiag_pos
        have hlt := (Q.natCast_lt_iff 0 (cellDeg cells (whiteCells cells)[i])).mp hpos'
        omega
    -- Positivity of `1 - xVal cells u` for ALL `u ∈ cells`
    have h1mx_pos : ∀ u ∈ cells, (0 : Q) < 1 - xVal cells u := by
      intro u hu
      rcases List.mem_append.mp ((perm_black_append_white cells).mem_iff.mp hu) with huB | huW
      · exact hpos_B u huB
      · exact hpos_W u huW
    -- Multiply `hsq_B` and `hsq_W` to get `T^8 ≤ (∏ d(u))^2 * ∏ (1 - x_u)`
    rw [hdet_GB] at hsq_B
    rw [hdet_GW] at hsq_W
    have hT2_nn : (0 : Q) ≤ ((TilingCount cells : Nat) : Q) ^ 2 := Q.pow_nonneg (Q.natCast_nonneg _) 2
    have hT4_nn : (0 : Q) ≤ ((TilingCount cells : Nat) : Q) ^ 2 * ((TilingCount cells : Nat) : Q) ^ 2 :=
      Q.mul_nonneg hT2_nn hT2_nn
    have hB_rhs_nn : (0 : Q) ≤ (prodList ((blackCells cells).map (fun u => ((cellDeg cells u : Nat) : Q))) *
        prodList ((blackCells cells).map (fun u => ((cellDeg cells u : Nat) : Q)))) *
        prodList ((blackCells cells).map (fun u => 1 - xVal cells u)) :=
      Q.le_trans hT4_nn hsq_B
    have hT8_le : ((TilingCount cells : Nat) : Q) ^ 8 ≤
        (prodList (cells.map (fun u => ((cellDeg cells u : Nat) : Q))) *
         prodList (cells.map (fun u => ((cellDeg cells u : Nat) : Q)))) *
        prodList (cells.map (fun u => 1 - xVal cells u)) := by
      have hm := Q.mul_le_mul hsq_B hsq_W hT4_nn hB_rhs_nn
      have hpow8 : (((TilingCount cells : Nat) : Q) ^ 2 * ((TilingCount cells : Nat) : Q) ^ 2) *
          (((TilingCount cells : Nat) : Q) ^ 2 * ((TilingCount cells : Nat) : Q) ^ 2) =
          ((TilingCount cells : Nat) : Q) ^ 8 := by domino_ring
      have hperm := perm_black_append_white cells
      have hd_all : prodList (cells.map (fun u => ((cellDeg cells u : Nat) : Q))) =
          prodList ((blackCells cells).map (fun u => ((cellDeg cells u : Nat) : Q))) *
          prodList ((whiteCells cells).map (fun u => ((cellDeg cells u : Nat) : Q))) := by
        rw [prodList_perm (hperm.map _), List.map_append, prodList_append]
      have hx_all : prodList (cells.map (fun u => 1 - xVal cells u)) =
          prodList ((blackCells cells).map (fun u => 1 - xVal cells u)) *
          prodList ((whiteCells cells).map (fun u => 1 - xVal cells u)) := by
        rw [prodList_perm (hperm.map _), List.map_append, prodList_append]
      rw [hpow8] at hm
      rw [hd_all, hx_all]
      generalize prodList ((blackCells cells).map (fun u => ((cellDeg cells u : Nat) : Q))) = dB at hm ⊢
      generalize prodList ((whiteCells cells).map (fun u => ((cellDeg cells u : Nat) : Q))) = dW at hm ⊢
      generalize prodList ((blackCells cells).map (fun u => 1 - xVal cells u)) = xB at hm ⊢
      generalize prodList ((whiteCells cells).map (fun u => 1 - xVal cells u)) = xW at hm ⊢
      have heq : (dB * dB * xB) * (dW * dW * xW) = (dB * dW * (dB * dW)) * (xB * xW) := by domino_ring
      rwa [heq] at hm
    -- Apply `Matrix.amgm_pow2 5` (`2^5 = 32`) to `f i = 1 - xVal cells cells[i]`!
    have hamgm : ((32 : Nat) : Q) ^ 32 * prodList (cells.map (fun u => 1 - xVal cells u)) ≤
        (((32 : Nat) : Q) - sumList (cells.map (xVal cells))) ^ 32 := by
      let f : Fin (2 ^ 5) → Q := fun i => 1 - xVal cells (cells[i.val]'(by omega))
      have hf_nn : ∀ i : Fin (2 ^ 5), (0 : Q) ≤ f i := fun i => (h1mx_pos _ (List.getElem_mem _)).1
      have hraw := Matrix.amgm_pow2 5 f hf_nn
      have hprod_f : Matrix.prod f = prodList (cells.map (fun u => 1 - xVal cells u)) := by
        rw [← matrix_prod_list cells (fun u => 1 - xVal cells u)]
        have hpc : ∀ (n1 n2 : Nat) (heq : n1 = n2) (g1 : Fin n1 → Q) (g2 : Fin n2 → Q),
            (∀ i : Fin n1, g1 i = g2 ⟨i.val, heq ▸ i.isLt⟩) → Matrix.prod g1 = Matrix.prod g2 := by
          intro n1 n2 heq g1 g2 hfg; subst heq; exact Matrix.prod_congr hfg
        exact hpc 32 cells.length hlen.symm f _ (fun _ => rfl)
      have hsum_f : Matrix.sum f = ((32 : Nat) : Q) - sumList (cells.map (xVal cells)) := by
        have h1 : Matrix.sum f = sumList (cells.map (fun u => 1 - xVal cells u)) := by
          rw [← matrix_sum_list cells (fun u => 1 - xVal cells u)]
          have hsc : ∀ (n1 n2 : Nat) (heq : n1 = n2) (g1 : Fin n1 → Q) (g2 : Fin n2 → Q),
              (∀ i : Fin n1, g1 i = g2 ⟨i.val, heq ▸ i.isLt⟩) → Matrix.sum g1 = Matrix.sum g2 := by
            intro n1 n2 heq g1 g2 hfg; subst heq; exact Matrix.sum_congr hfg
          exact hsc 32 cells.length hlen.symm f _ (fun _ => rfl)
        rw [h1, sumList_sub, sumList_map_const, hlen]
        domino_ring
      rwa [hprod_f, hsum_f] at hraw
    -- Combine with `sum_xVal_ge_pillar2X`, `deg_prod_sq_eq`, and `pillar2_degseq_bound`!
    let n1 := cells.countP (fun u => decide (cellDeg cells u = 1))
    let n2 := cells.countP (fun u => decide (cellDeg cells u = 2))
    let n3 := cells.countP (fun u => decide (cellDeg cells u = 3))
    let n4 := cells.countP (fun u => decide (cellDeg cells u = 4))
    have ⟨hcnt_sum, hcnt_deg⟩ := degree_counts_identities hV hdeg_pos
    rw [hlen] at hcnt_sum
    have hx_ge : pillar2X n3 n4 ≤ sumList (cells.map (xVal cells)) := sum_xVal_ge_pillar2X hV hdeg_pos
    have hsub_nn : (0 : Q) ≤ ((32 : Nat) : Q) - sumList (cells.map (xVal cells)) := by
      have h1 : ((32 : Nat) : Q) - sumList (cells.map (xVal cells)) =
          sumList (cells.map (fun u => 1 - xVal cells u)) := by
        rw [sumList_sub, sumList_map_const, hlen]; domino_ring
      rw [h1]
      have hnn : ∀ (L : List Cell), (∀ u ∈ L, (0 : Q) ≤ 1 - xVal cells u) →
          (0 : Q) ≤ sumList (L.map (fun u => 1 - xVal cells u)) := by
        intro L hL
        induction L with
        | nil => exact Q.le_refl 0
        | cons a as ih =>
          simp only [List.map_cons, sumList_cons]
          have h1 := hL a (by simp)
          have h2 := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
          have h3 := Q.le_trans (q_add_le_add_right h1 0) (q_add_le_add_left h2 _)
          rwa [show (0 : Q) + 0 = 0 by domino_ring] at h3
      exact hnn cells (fun u hu => (h1mx_pos u hu).1)
    have hsub_le : ((32 : Nat) : Q) - sumList (cells.map (xVal cells)) ≤ ((32 : Nat) : Q) - pillar2X n3 n4 := by
      change Q.nonneg ((((32 : Nat) : Q) - pillar2X n3 n4) - (((32 : Nat) : Q) - sumList (cells.map (xVal cells))))
      have heq : (((32 : Nat) : Q) - pillar2X n3 n4) - (((32 : Nat) : Q) - sumList (cells.map (xVal cells))) =
          sumList (cells.map (xVal cells)) - pillar2X n3 n4 := by domino_ring
      rw [heq]; exact hx_ge
    have hamgm2 : ((32 : Nat) : Q) ^ 32 * prodList (cells.map (fun u => 1 - xVal cells u)) ≤
        (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 :=
      Q.le_trans hamgm (Q.pow_le_pow hsub_nn hsub_le 32)
    have h32_nn : (0 : Q) ≤ ((32 : Nat) : Q) ^ 32 := Q.pow_nonneg (Q.natCast_nonneg 32) 32
    have hdp_eq := deg_prod_sq_eq hV hdeg_pos
    have hdp_nn : (0 : Q) ≤ prodList (cells.map (fun u => ((cellDeg cells u : Nat) : Q))) *
        prodList (cells.map (fun u => ((cellDeg cells u : Nat) : Q))) := by
      rw [hdp_eq]; exact pillar2_base_nonneg n2 n3 n4
    have hstep1 := Q.mul_le_mul_of_nonneg_left hT8_le h32_nn
    have hstep2 := Q.mul_le_mul_of_nonneg_left hamgm2 hdp_nn
    have hmid_eq : ((32 : Nat) : Q) ^ 32 * ((prodList (cells.map (fun u => ((cellDeg cells u : Nat) : Q))) *
          prodList (cells.map (fun u => ((cellDeg cells u : Nat) : Q)))) *
          prodList (cells.map (fun u => 1 - xVal cells u))) =
        (prodList (cells.map (fun u => ((cellDeg cells u : Nat) : Q))) *
          prodList (cells.map (fun u => ((cellDeg cells u : Nat) : Q)))) *
          (((32 : Nat) : Q) ^ 32 * prodList (cells.map (fun u => 1 - xVal cells u))) := by
      generalize ((32 : Nat) : Q) ^ 32 = c32
      generalize prodList (cells.map (fun u => ((cellDeg cells u : Nat) : Q))) = dp
      generalize prodList (cells.map (fun u => 1 - xVal cells u)) = px
      domino_ring
    rw [hmid_eq] at hstep1
    have hbound_F8 : ((32 : Nat) : Q) ^ 32 * ((TilingCount cells : Nat) : Q) ^ 8 ≤ pillar2F8 n2 n3 n4 := by
      have h := Q.le_trans hstep1 hstep2
      rwa [hdp_eq] at h
    have hstrict : ((32 : Nat) : Q) ^ 32 * ((TilingCount cells : Nat) : Q) ^ 8 <
        ((32 : Nat) : Q) ^ 32 * ((1895 : Nat) : Q) ^ 8 :=
      Q.lt_of_le_of_lt hbound_F8 (pillar2_degseq_bound hcnt_sum hcnt_deg hedge)
    -- Deduce `TilingCount cells < 1895`, i.e., `TilingCount cells ≤ 1894`!
    apply Classical.byContradiction
    intro hgt
    have hge : 1895 ≤ TilingCount cells := by omega
    have hq_ge : ((1895 : Nat) : Q) ≤ ((TilingCount cells : Nat) : Q) := (Q.natCast_le_iff _ _).mpr hge
    have hpow_ge : ((1895 : Nat) : Q) ^ 8 ≤ ((TilingCount cells : Nat) : Q) ^ 8 :=
      Q.pow_le_pow (Q.natCast_nonneg 1895) hq_ge 8
    have hmul_ge := Q.mul_le_mul_of_nonneg_left hpow_ge h32_nn
    exact hstrict.2 hmul_ge

/-- Exact signature of `hPillar2` in `no32_of_pillar2_pillar4`:
    every canonically sorted connected 32-cell board with `edgeCount ≤ 46` has `TilingCount ≠ 2000`. -/
theorem pillar2_low_edge_ne_2000 (cells : List Cell)
    (hs : cells.Pairwise (fun a b => cellLt a b = true))
    (_hc : BoardConnected cells) (hlen : cells.length = 32)
    (hedge : edgeCount cells ≤ 46) :
    TilingCount cells ≠ 2000 := by
  have hle := pillar2_low_edge_bound hs hlen hedge
  omega

/-- 32-cell non-existence theorem with Pillars 1, 2, AND 3 completely discharged!
    ONLY `hPillar4` (the 24 true bounding boxes) remains. -/
theorem no32_of_pillar4
    (hPillar4 : ∀ a b : Int, (a, b) ∈ boxDimensions24 →
      ∀ cells : List Cell,
        cells.Pairwise (fun x y => cellLt x y = true) →
        BoardConnected cells → cells.length = 32 →
        InTrueBox a b cells → TilingCount cells ≠ 2000)
    {cells : List Cell}
    (hs : cells.Pairwise (fun a b => cellLt a b = true))
    (hc : BoardConnected cells) (hlen : cells.length = 32) :
    TilingCount cells ≠ 2000 :=
  no32_of_pillar2_pillar4 pillar2_low_edge_ne_2000 hPillar4 hs hc hlen

/-- Exclusion of all connected boards of area `< 34` with Pillars 1, 2, AND 3 completely discharged!
    ONLY `hPillar4` (the 24 true bounding boxes) remains. -/
theorem no_below_34_of_pillar4
    (hPillar4 : ∀ a b : Int, (a, b) ∈ boxDimensions24 →
      ∀ cells : List Cell,
        cells.Pairwise (fun x y => cellLt x y = true) →
        BoardConnected cells → cells.length = 32 →
        InTrueBox a b cells → TilingCount cells ≠ 2000)
    {cells : List Cell}
    (hs : cells.Pairwise (fun a b => cellLt a b = true))
    (hc : BoardConnected cells) (hlen : cells.length < 34) :
    TilingCount cells ≠ 2000 :=
  no_below_34_of_pillar2_pillar4 pillar2_low_edge_ne_2000 hPillar4 hs hc hlen

end Domino32
