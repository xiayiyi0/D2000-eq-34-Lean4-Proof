import Domino32.KasteleynCycle
import Domino32.MatrixDet

namespace Domino32

/-! # Bipartite Kasteleyn Theorem on Finite Grid Polyominoes (`|det K| = T(V)`)

This module proves the bipartite Kasteleyn theorem directly from `Domino32.Matrix.det`
(row-0 cofactor expansion) and `Domino32.kasteleyn_cycle_parity` (from `KasteleynCycle.lean`),
with zero Mathlib and zero abstract permutation-group library:
1. Checkerboard coloring (`isBlack`, `blackCells`, `whiteCells`).
2. Direct row-0 cofactor expansion of `Matrix.det` into `allBijs n` weighted by `invBit`.
3. `invBit` flips under transpositions (`swapFun`) and shifts by `(k - 1) % 2` under `shiftRight`.
4. Bijection between valid bipartite bijections and `matchingEnum V` (`CanonicalMatching V`).
5. Sign agreement of all valid bipartite matchings via alternating-cycle decomposition and
   `kasteleyn_cycle_parity`.
6. Main theorem `kasteleyn_det_sq`: `(Matrix.det (kasteleynMat V hm)) ^ 2 = ((TilingCount V : Q)) ^ 2`.
-/

/-! ## Private list/Fin helpers -/

private theorem mem_finRange_kc {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have h1 : i = (List.finRange n)[i.val]'(by simp) := by
    simp only [List.getElem_finRange]; exact Fin.ext rfl
  rw [h1]; exact List.getElem_mem _

private theorem nodup_finRange_kc (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.finRange_succ]
    apply List.nodup_cons.mpr
    refine ⟨?_, nodup_map_of_injective (fun a b h => Fin.succ_inj.mp h) ih⟩
    intro hm
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
    exact Fin.succ_ne_zero a ha

private theorem nodup_append_iff_k {α : Type} {l₁ l₂ : List α} :
    (l₁ ++ l₂).Nodup ↔ l₁.Nodup ∧ l₂.Nodup ∧ (∀ x, x ∈ l₁ → x ∉ l₂) := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or, ih]
    constructor
    · rintro ⟨⟨ha1, ha2⟩, has, hl2, hdisj⟩
      refine ⟨⟨ha1, has⟩, hl2, fun x hx => ?_⟩
      rcases hx with rfl | hxs
      · exact ha2
      · exact hdisj x hxs
    · rintro ⟨⟨ha1, has⟩, hl2, hdisj⟩
      exact ⟨⟨ha1, hdisj a (Or.inl rfl)⟩, has, hl2, fun x hx => hdisj x (Or.inr hx)⟩

private theorem perm_of_nodup_mem_iff_kc {α : Type} [DecidableEq α] {l₁ l₂ : List α}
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
      · rw [List.mem_erase_of_ne hxa, ← hm x]
        simp [hxa]
    exact (List.Perm.cons a (ih has h2' hm')).trans hperm.symm

private theorem getElem_inj_of_nodup {α : Type} {l : List α} (hn : l.Nodup)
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

private theorem xorList_single_ite {α : Type} [DecidableEq α] {l : List α} (hn : l.Nodup)
    {a : α} (ha : a ∈ l) (v : Bool) :
    xorList (l.map (fun x => if x = a then v else false)) = v := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.nodup_cons.mp hn with ⟨hb_not, hbs⟩
    simp only [List.map_cons, xorList_cons]
    rcases List.mem_cons.mp ha with rfl | habs
    · simp only [↓reduceIte]
      have hz : ∀ x ∈ bs, (if x = a then v else false) = false := fun x hx =>
        if_neg (fun h => hb_not (by rw [← h]; exact hx))
      rw [xorList_map_congr hz, xorList_map_const_false, xor_false']
    · have hne : b ≠ a := fun h => hb_not (by rw [h]; exact habs)
      rw [if_neg hne, false_xor', ih hbs habs]

private theorem perm_flatMap_kc {α β : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → List β) :
    (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.refl []
  | cons a _ ih => simp only [List.flatMap_cons]; exact ih.append_left (f a)
  | swap a b l =>
    simp only [List.flatMap_cons]
    have h1 : (f b ++ (f a ++ l.flatMap f)).Perm ((f b ++ f a) ++ l.flatMap f) := by
      simp [List.append_assoc]
    have h2 : ((f b ++ f a) ++ l.flatMap f).Perm ((f a ++ f b) ++ l.flatMap f) :=
      List.perm_append_comm.append_right _
    have h3 : ((f a ++ f b) ++ l.flatMap f).Perm (f a ++ (f b ++ l.flatMap f)) := by
      simp [List.append_assoc]
    exact h1.trans (h2.trans h3)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def iterFun {m : Nat} (π : Fin m → Fin m) (b₀ : Fin m) : Nat → Fin m
  | 0 => b₀
  | k + 1 => π (iterFun π b₀ k)

/-! ## Section 1: Checkerboard coloring -/

def isBlack (p : Cell) : Bool := (p.1 + p.2) % 2 == 0

def blackCells (V : List Cell) : List Cell := V.filter isBlack
def whiteCells (V : List Cell) : List Cell := V.filter (fun p => !isBlack p)

theorem adjacent_color_flip {p q : Cell} (h : adjacent p q = true) :
    isBlack p ≠ isBlack q := by
  simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  intro heq
  cases hp : isBlack p <;> cases hq : isBlack q
  · simp only [isBlack, beq_eq_false_iff_ne] at hp hq; omega
  · rw [hp, hq] at heq; contradiction
  · rw [hp, hq] at heq; contradiction
  · simp only [isBlack, beq_iff_eq] at hp hq; omega

theorem isBlack_eq_false_of_adjacent_true {p q : Cell} (h : adjacent p q = true)
    (hp : isBlack p = true) : isBlack q = false := by
  have hne := adjacent_color_flip h
  cases hq : isBlack q
  · rfl
  · exact absurd (hp.trans hq.symm) hne

theorem isBlack_eq_true_of_adjacent_false {p q : Cell} (h : adjacent p q = true)
    (hp : isBlack p = false) : isBlack q = true := by
  have hne := adjacent_color_flip h
  cases hq : isBlack q
  · exact absurd (hp.trans hq.symm) hne
  · rfl

theorem perm_black_append_white (V : List Cell) :
    V.Perm (blackCells V ++ whiteCells V) := by
  induction V with
  | nil => simp [blackCells, whiteCells]
  | cons p ps ih =>
    simp only [blackCells, whiteCells, List.filter_cons]
    cases hp : isBlack p
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have h1 : (p :: ps).Perm (p :: (blackCells ps ++ whiteCells ps)) := List.Perm.cons p ih
      have h2 : (p :: (blackCells ps ++ whiteCells ps)).Perm (blackCells ps ++ (p :: whiteCells ps)) := by
        exact List.perm_middle.symm
      exact h1.trans h2
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons p ih

theorem blackCells_nodup {V : List Cell} (hV : V.Nodup) : (blackCells V).Nodup :=
  hV.filter isBlack

theorem whiteCells_nodup {V : List Cell} (hV : V.Nodup) : (whiteCells V).Nodup :=
  hV.filter (fun p => !isBlack p)

theorem blackCells_disj_whiteCells (V : List Cell) :
    ∀ x, x ∈ blackCells V → x ∉ whiteCells V := by
  intro x h1 h2
  simp only [blackCells, whiteCells, List.mem_filter, Bool.not_eq_true'] at h1 h2
  rw [h1.2] at h2
  exact Bool.noConfusion h2.2

theorem blackCells_length_add_whiteCells_length (V : List Cell) :
    (blackCells V).length + (whiteCells V).length = V.length := by
  have h := (perm_black_append_white V).length_eq
  rw [List.length_append] at h
  exact h.symm

theorem balanced_of_canonicalMatching {V : List Cell} {m : Tiling}
    (hm : CanonicalMatching V m) :
    (blackCells V).length = (whiteCells V).length ∧ (blackCells V).length = m.length := by
  have hperm := hm.covers
  have hB : (blackCells (tilingCells m)).length = m.length := by
    have hval := hm.valid
    clear hperm hm
    induction m with
    | nil => rfl
    | cons d ds ih =>
      have hadj : adjacent d.1 d.2 = true := (hval d (by simp)).1.2.2
      have htail := ih (fun e he => hval e (List.mem_cons_of_mem d he))
      simp only [tilingCells_cons, blackCells, List.filter_cons, List.length_cons] at htail ⊢
      cases hb : isBlack d.1
      · rw [isBlack_eq_true_of_adjacent_false hadj hb]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact congrArg (· + 1) htail
      · rw [isBlack_eq_false_of_adjacent_true hadj hb]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
        exact congrArg (· + 1) htail
  have hW : (whiteCells (tilingCells m)).length = m.length := by
    have hval := hm.valid
    clear hperm hm hB
    induction m with
    | nil => rfl
    | cons d ds ih =>
      have hadj : adjacent d.1 d.2 = true := (hval d (by simp)).1.2.2
      have htail := ih (fun e he => hval e (List.mem_cons_of_mem d he))
      simp only [tilingCells_cons, whiteCells, List.filter_cons, List.length_cons] at htail ⊢
      cases hb : isBlack d.1
      · rw [isBlack_eq_true_of_adjacent_false hadj hb]
        simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.length_cons]
        exact congrArg (· + 1) htail
      · rw [isBlack_eq_false_of_adjacent_true hadj hb]
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact congrArg (· + 1) htail
  have hBp : (blackCells (tilingCells m)).length = (blackCells V).length :=
    (hperm.filter isBlack).length_eq
  have hWp : (whiteCells (tilingCells m)).length = (whiteCells V).length :=
    (hperm.filter (fun p => !isBlack p)).length_eq
  omega

theorem tilingCount_eq_zero_of_unbalanced {V : List Cell}
    (hs : V.Pairwise (fun a b => cellLt a b = true))
    (hne : (blackCells V).length ≠ (whiteCells V).length) :
    TilingCount V = 0 := by
  unfold TilingCount
  cases hm : matchingEnum V with
  | nil => rfl
  | cons m ms =>
    exfalso
    have hcm := matchingEnum_sound hs (by rw [hm]; exact List.mem_cons_self)
    exact hne (balanced_of_canonicalMatching hcm).1

/-! ## Section 2: Sign bits and Kasteleyn bipartite matrix -/

def bitSign (b : Bool) : Q := if b then (-1 : Q) else (1 : Q)

@[simp] theorem bitSign_false : bitSign false = 1 := rfl
@[simp] theorem bitSign_true : bitSign true = -1 := rfl

theorem bitSign_xor (a b : Bool) : bitSign (xor a b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> (simp [bitSign]; domino_ring)

theorem bitSign_sq (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> (simp [bitSign]; domino_ring)

theorem bitSign_decide_odd (j : Nat) :
    bitSign (decide (j % 2 = 1)) = Matrix.alternatingSign j := by
  unfold bitSign Matrix.alternatingSign
  have h := Nat.mod_two_eq_zero_or_one j
  rcases h with h0 | h1
  · simp [h0]
  · simp [h1]

def kasteleynEntry (V : List Cell) (p q : Cell) : Q :=
  if adjacent p q then bitSign (kasteleynBit V (edgeOfCells p q)) else 0

def kasteleynMat (V : List Cell) (hm : (blackCells V).length = (whiteCells V).length) :
    Matrix (blackCells V).length (blackCells V).length :=
  fun i j => kasteleynEntry V (blackCells V)[i.val] ((whiteCells V)[j.val]'(hm ▸ j.isLt))

/-! ## Section 3: Sum over lists and `allBijs` expansion of `Matrix.det` -/

def sumList : List Q → Q
  | [] => 0
  | x :: xs => x + sumList xs

@[simp] theorem sumList_nil : sumList [] = 0 := rfl
@[simp] theorem sumList_cons (x : Q) (xs : List Q) : sumList (x :: xs) = x + sumList xs := rfl

theorem sumList_append (l₁ l₂ : List Q) : sumList (l₁ ++ l₂) = sumList l₁ + sumList l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, sumList_nil]; domino_ring
  | cons x xs ih => simp only [List.cons_append, sumList_cons, ih]; domino_ring

theorem sumList_mul_left (a : Q) (l : List Q) :
    sumList (l.map (fun x => a * x)) = a * sumList l := by
  induction l with
  | nil => simp only [List.map_nil, sumList_nil]; domino_ring
  | cons x xs ih => simp only [List.map_cons, sumList_cons, ih]; domino_ring

theorem sumList_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Q) :
    sumList ((l.flatMap f).map g) = sumList (l.map (fun a => sumList ((f a).map g))) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, sumList_append, List.map_cons, sumList_cons, ih]

theorem sumList_map_congr {α : Type} {l : List α} {f g : α → Q}
    (h : ∀ x ∈ l, f x = g x) : sumList (l.map f) = sumList (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, sumList_cons]
    rw [h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumList_map_const {α : Type} (l : List α) (c : Q) :
    sumList (l.map (fun _ => c)) = (l.length : Q) * c := by
  induction l with
  | nil => simp only [List.map_nil, sumList_nil, List.length_nil]; change (0 : Q) = (0 : Q) * c; domino_ring
  | cons a as ih =>
    simp only [List.map_cons, sumList_cons, ih, List.length_cons]
    rw [Q.natCast_add]
    have h1 : ((1 : Nat) : Q) = 1 := rfl
    rw [h1]
    generalize (as.length : Q) = len
    domino_ring

theorem sumList_filter_zero {α : Type} (l : List α) (p : α → Bool) (f : α → Q)
    (hzero : ∀ x ∈ l, p x = false → f x = 0) :
    sumList (l.map f) = sumList ((l.filter p).map f) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, sumList_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hzero a (by simp) hp, ih (fun x hx => hzero x (List.mem_cons_of_mem a hx))]
      domino_ring
    · simp only [↓reduceIte, List.map_cons, sumList_cons]
      rw [ih (fun x hx => hzero x (List.mem_cons_of_mem a hx))]

theorem matrix_sum_eq_sumList {n : Nat} (f : Fin n → Q) :
    Matrix.sum f = sumList ((List.finRange n).map f) := by
  unfold Matrix.sum
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.foldr_cons, List.map_cons, sumList_cons, ih]

def IsBij {n : Nat} (σ : Fin n → Fin n) : Prop :=
  (∀ i j, σ i = σ j → i = j) ∧ (∀ y, ∃ x, σ x = y)

theorem skipFin_lt {n : Nat} (j : Fin (n + 1)) (k : Fin n) :
    (Matrix.skipFin j k).val < j.val ↔ k.val < j.val := by
  unfold Matrix.skipFin
  split <;> (dsimp; omega)

theorem skipFin_ne {n : Nat} (j : Fin (n + 1)) (k : Fin n) :
    Matrix.skipFin j k ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  unfold Matrix.skipFin at hv
  split at hv <;> (dsimp at hv; omega)

theorem skipFin_strictMono {n : Nat} (j : Fin (n + 1)) (a b : Fin n) :
    (Matrix.skipFin j a).val < (Matrix.skipFin j b).val ↔ a.val < b.val := by
  unfold Matrix.skipFin
  split <;> split <;> (dsimp; omega)

theorem skipFin_inj {n : Nat} (j : Fin (n + 1)) {a b : Fin n}
    (h : Matrix.skipFin j a = Matrix.skipFin j b) : a = b := by
  have hv := congrArg Fin.val h
  unfold Matrix.skipFin at hv
  by_cases ha : a.val < j.val <;> by_cases hb : b.val < j.val
  · simp only [dif_pos ha, dif_pos hb] at hv; exact Fin.ext hv
  · simp only [dif_pos ha, dif_neg hb] at hv; omega
  · simp only [dif_neg ha, dif_pos hb] at hv; omega
  · simp only [dif_neg ha, dif_neg hb] at hv; apply Fin.ext; omega

def unskipFin {n : Nat} (j y : Fin (n + 1)) (hne : y ≠ j) : Fin n :=
  if h : y.val < j.val then ⟨y.val, by omega⟩
  else ⟨y.val - 1, by
    have : y.val ≠ j.val := fun heq => hne (Fin.ext heq)
    omega⟩

theorem skipFin_unskipFin {n : Nat} (j y : Fin (n + 1)) (hne : y ≠ j) :
    Matrix.skipFin j (unskipFin j y hne) = y := by
  unfold Matrix.skipFin unskipFin
  by_cases h : y.val < j.val
  · simp only [dif_pos h]
  · have hne' : y.val ≠ j.val := fun heq => hne (Fin.ext heq)
    simp only [dif_neg h]
    rw [dif_neg (by omega)]
    apply Fin.ext; dsimp; omega

def liftPerm {n : Nat} (j : Fin (n + 1)) (τ : Fin n → Fin n) : Fin (n + 1) → Fin (n + 1) :=
  fun i => if h : i.val = 0 then j else Matrix.skipFin j (τ ⟨i.val - 1, by omega⟩)

@[simp] theorem liftPerm_zero {n : Nat} (j : Fin (n + 1)) (τ : Fin n → Fin n) :
    liftPerm j τ 0 = j := rfl

@[simp] theorem liftPerm_succ {n : Nat} (j : Fin (n + 1)) (τ : Fin n → Fin n) (i : Fin n) :
    liftPerm j τ i.succ = Matrix.skipFin j (τ i) := by
  unfold liftPerm
  simp only [Fin.succ, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]

theorem liftPerm_bij {n : Nat} (j : Fin (n + 1)) {τ : Fin n → Fin n} (hτ : IsBij τ) :
    IsBij (liftPerm j τ) := by
  constructor
  · intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b' =>
        simp only [liftPerm_zero, liftPerm_succ] at hab
        exact absurd hab.symm (skipFin_ne j (τ b'))
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        simp only [liftPerm_zero, liftPerm_succ] at hab
        exact absurd hab (skipFin_ne j (τ a'))
      | succ b' =>
        simp only [liftPerm_succ] at hab
        exact congrArg Fin.succ (hτ.1 a' b' (skipFin_inj j hab))
  · intro y
    by_cases hy : y = j
    · exact ⟨0, by simp [hy]⟩
    · obtain ⟨x, hx⟩ := hτ.2 (unskipFin j y hy)
      refine ⟨x.succ, ?_⟩
      simp only [liftPerm_succ, hx, skipFin_unskipFin]

theorem liftPerm_inj {n : Nat} {j₁ j₂ : Fin (n + 1)} {τ₁ τ₂ : Fin n → Fin n}
    (h : liftPerm j₁ τ₁ = liftPerm j₂ τ₂) : j₁ = j₂ ∧ τ₁ = τ₂ := by
  have hj : j₁ = j₂ := by
    have := congrFun h 0
    simpa using this
  subst hj
  refine ⟨rfl, ?_⟩
  funext i
  have := congrFun h i.succ
  simp only [liftPerm_succ] at this
  exact skipFin_inj j₁ this

def allBijs : (n : Nat) → List (Fin n → Fin n)
  | 0 => [fun i => i.elim0]
  | n + 1 => (List.finRange (n + 1)).flatMap (fun j => (allBijs n).map (liftPerm j))

theorem allBijs_bij : ∀ {n : Nat} {σ : Fin n → Fin n}, σ ∈ allBijs n → IsBij σ
  | 0, σ, _ => ⟨fun i => i.elim0, fun y => y.elim0⟩
  | n + 1, σ, h => by
    simp only [allBijs, List.mem_flatMap, List.mem_map] at h
    obtain ⟨j, _, τ, hτ, rfl⟩ := h
    exact liftPerm_bij j (allBijs_bij hτ)

theorem allBijs_nodup : ∀ n : Nat, (allBijs n).Nodup
  | 0 => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | n + 1 => by
    simp only [allBijs]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      exact nodup_map_of_injective (fun a b h => (liftPerm_inj h).2) (allBijs_nodup n)
    · apply (nodup_finRange_kc (n + 1)).imp
      intro j₁ j₂ hne σ₁ hσ₁ σ₂ hσ₂ heq
      obtain ⟨τ₁, _, rfl⟩ := List.mem_map.mp hσ₁
      obtain ⟨τ₂, _, rfl⟩ := List.mem_map.mp hσ₂
      exact hne (liftPerm_inj heq).1

theorem mem_allBijs_of_bij : ∀ {n : Nat} {σ : Fin n → Fin n}, IsBij σ → σ ∈ allBijs n
  | 0, σ, _ => by
    simp only [allBijs, List.mem_singleton]
    funext i; exact i.elim0
  | n + 1, σ, hσ => by
    let j := σ 0
    have hne : ∀ i : Fin n, σ i.succ ≠ j := fun i heq =>
      Fin.succ_ne_zero i (hσ.1 i.succ 0 heq)
    let τ : Fin n → Fin n := fun i => unskipFin j (σ i.succ) (hne i)
    have hτ : IsBij τ := by
      constructor
      · intro a b hab
        have h1 : Matrix.skipFin j (τ a) = Matrix.skipFin j (τ b) := congrArg (Matrix.skipFin j) hab
        simp only [τ, skipFin_unskipFin] at h1
        exact Fin.succ_inj.mp (hσ.1 a.succ b.succ h1)
      · intro y
        obtain ⟨x, hx⟩ := hσ.2 (Matrix.skipFin j y)
        cases x using Fin.cases with
        | zero => exact absurd hx.symm (skipFin_ne j y)
        | succ x' =>
          refine ⟨x', ?_⟩
          apply skipFin_inj j
          simp only [τ, skipFin_unskipFin, hx]
    have hlift : liftPerm j τ = σ := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i' => simp only [liftPerm_succ, τ, skipFin_unskipFin]
    simp only [allBijs, List.mem_flatMap, List.mem_map]
    exact ⟨j, mem_finRange_kc j, τ, mem_allBijs_of_bij hτ, hlift⟩

/-! ## Section 4: Inversion parity `invBit` and Leibniz expansion of `Matrix.det` -/

def invBit {n : Nat} (σ : Fin n → Fin n) : Bool :=
  xorList ((List.finRange n).flatMap (fun i =>
    (List.finRange n).map (fun k => decide (i.val < k.val ∧ (σ k).val < (σ i).val))))

theorem xorList_flatMap_kc {α β : Type} (l : List α) (f : α → List β) (g : β → Bool) :
    xorList ((l.flatMap f).map g) = xorList (l.map (fun a => xorList ((f a).map g))) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, xorList_append, List.map_cons, xorList_cons, ih]

theorem xorList_flatMap_id {α : Type} (l : List α) (f : α → List Bool) :
    xorList (l.flatMap f) = xorList (l.map (fun a => xorList (f a))) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, xorList_append, List.map_cons, xorList_cons, ih]

theorem xorList_finRange_succ {n : Nat} (f : Fin (n + 1) → Bool) :
    xorList ((List.finRange (n + 1)).map f) =
      xor (f 0) (xorList ((List.finRange n).map (fun i => f i.succ))) := by
  rw [List.finRange_succ, List.map_cons, xorList_cons, List.map_map]
  rfl

theorem xorList_finRange_lt (n k : Nat) (hk : k ≤ n) :
    xorList ((List.finRange n).map (fun i : Fin n => decide (i.val < k))) =
      decide (k % 2 = 1) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    rw [xorList_finRange_succ]
    cases k with
    | zero =>
      simp only [Fin.val_zero, Nat.not_lt_zero, decide_false, false_xor']
      rw [xorList_map_const_false]
      rfl
    | succ k' =>
      have h0 : decide ((0 : Fin (n + 1)).val < k' + 1) = true := decide_eq_true (by simp)
      rw [h0]
      have hcongr : ∀ i ∈ List.finRange n,
          decide (i.succ.val < k' + 1) = decide (i.val < k') := by
        intro i _; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Fin.val_succ]; omega
      rw [xorList_map_congr hcongr, ih k' (by omega)]
      have hm := Nat.mod_two_eq_zero_or_one k'
      rcases hm with h | h
      · have h2 : (k' + 1) % 2 = 1 := by omega
        simp [h, h2]
      · have h2 : (k' + 1) % 2 = 0 := by omega
        simp [h, h2]

theorem perm_map_bij {n : Nat} {τ : Fin n → Fin n} (hτ : IsBij τ) :
    ((List.finRange n).map τ).Perm (List.finRange n) := by
  apply perm_of_nodup_mem_iff_kc
  · exact nodup_map_of_injective hτ.1 (nodup_finRange_kc n)
  · exact nodup_finRange_kc n
  · intro y
    simp only [List.mem_map, mem_finRange_kc, true_and, iff_true]
    exact hτ.2 y

theorem invBit_liftPerm {n : Nat} (j : Fin (n + 1)) {τ : Fin n → Fin n} (hτ : IsBij τ) :
    invBit (liftPerm j τ) = xor (decide (j.val % 2 = 1)) (invBit τ) := by
  unfold invBit
  rw [xorList_flatMap_id, xorList_flatMap_id, xorList_finRange_succ]
  congr 1
  · rw [xorList_finRange_succ]
    have h00 : decide ((0 : Fin (n + 1)).val < (0 : Fin (n + 1)).val ∧
        (liftPerm j τ 0).val < (liftPerm j τ 0).val) = false := decide_eq_false (by simp)
    rw [h00, false_xor']
    have hcongr : ∀ k ∈ List.finRange n,
        decide ((0 : Fin (n + 1)).val < k.succ.val ∧ (liftPerm j τ k.succ).val < (liftPerm j τ 0).val) =
        decide ((τ k).val < j.val) := by
      intro k _
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Fin.val_zero, Fin.val_succ, liftPerm_zero, liftPerm_succ,
        Nat.zero_lt_succ, true_and, skipFin_lt]
    rw [xorList_map_congr hcongr]
    have hperm := perm_map_bij hτ
    have hmap : ((List.finRange n).map (fun k => decide ((τ k).val < j.val))) =
        ((List.finRange n).map τ).map (fun y => decide (y.val < j.val)) := by
      rw [List.map_map]; rfl
    rw [hmap, xorList_perm (hperm.map _)]
    exact xorList_finRange_lt n j.val (by omega)
  · apply xorList_map_congr
    intro i _
    rw [xorList_finRange_succ]
    have hi0 : decide (i.succ.val < (0 : Fin (n + 1)).val ∧
        (liftPerm j τ 0).val < (liftPerm j τ i.succ).val) = false := decide_eq_false (by simp)
    rw [hi0, false_xor']
    apply xorList_map_congr
    intro k _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Fin.val_succ, liftPerm_succ, skipFin_strictMono]
    omega

theorem det_eq_sumList_allBijs : ∀ {n : Nat} (A : Matrix n n),
    Matrix.det A =
      sumList ((allBijs n).map (fun σ => bitSign (invBit σ) * Matrix.prod (fun i => A i (σ i))))
  | 0, A => by
    simp only [Matrix.det, allBijs, List.map_cons, List.map_nil, sumList_cons, sumList_nil]
    have hi : invBit (fun i : Fin 0 => i.elim0) = false := rfl
    have hp : Matrix.prod (fun i : Fin 0 => A i i.elim0) = 1 := rfl
    rw [hi, hp, bitSign_false]
    domino_ring
  | n + 1, A => by
    simp only [Matrix.det, allBijs]
    rw [matrix_sum_eq_sumList, sumList_flatMap]
    apply sumList_map_congr
    intro j _
    rw [det_eq_sumList_allBijs (Matrix.minor A 0 j), List.map_map, ← sumList_mul_left, List.map_map]
    apply sumList_map_congr
    intro τ hτ
    dsimp only [Function.comp_apply]
    have hbij := allBijs_bij hτ
    rw [invBit_liftPerm j hbij, bitSign_xor, bitSign_decide_odd, Matrix.prod_succ]
    have hprod_eq : Matrix.prod (fun i : Fin n => Matrix.minor A 0 j i (τ i)) =
        Matrix.prod (fun i : Fin n => A i.succ (liftPerm j τ i.succ)) := by
      apply Matrix.prod_congr; intro i
      simp only [Matrix.minor, liftPerm_succ]
      have h0 : Matrix.skipFin 0 i = i.succ := by
        unfold Matrix.skipFin; simp [Fin.succ]
      rw [h0]
    rw [hprod_eq, liftPerm_zero]
    generalize Matrix.alternatingSign j.val = s1
    generalize bitSign (invBit τ) = s2
    generalize A 0 j = a0
    generalize Matrix.prod (fun i : Fin n => A i.succ (liftPerm j τ i.succ)) = pr
    domino_ring

/-! ## Section 5: Transposition flips `invBit`, and cycle shift changes `invBit` by `(k - 1) % 2` -/

def swapFun {n : Nat} (σ : Fin n → Fin n) (a b : Fin n) : Fin n → Fin n :=
  fun i => if i = a then σ b else if i = b then σ a else σ i

theorem swapFun_comm {n : Nat} (σ : Fin n → Fin n) (a b : Fin n) :
    swapFun σ a b = swapFun σ b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · funext i
    unfold swapFun
    by_cases ha : i = a
    · subst ha; simp [hab]
    · by_cases hb : i = b
      · subst hb; simp [hab, Ne.symm hab]
      · simp [ha, hb]

theorem swapFun_bij {n : Nat} {σ : Fin n → Fin n} (hσ : IsBij σ) (a b : Fin n) :
    IsBij (swapFun σ a b) := by
  by_cases hab : a = b
  · subst hab
    have hEq : swapFun σ a a = σ := by funext i; unfold swapFun; by_cases h : i = a <;> simp [h]
    rw [hEq]; exact hσ
  · constructor
    · intro i j hij
      unfold swapFun at hij
      by_cases hia : i = a
      · by_cases hja : j = a
        · exact hia.trans hja.symm
        · by_cases hjb : j = b
          · simp only [if_pos hia, if_neg hja, if_pos hjb] at hij
            exact absurd (hσ.1 b a hij) (Ne.symm hab)
          · simp only [if_pos hia, if_neg hja, if_neg hjb] at hij
            exact absurd (hσ.1 b j hij).symm hjb
      · by_cases hib : i = b
        · by_cases hja : j = a
          · simp only [if_neg hia, if_pos hib, if_pos hja] at hij
            exact absurd (hσ.1 a b hij) hab
          · by_cases hjb : j = b
            · exact hib.trans hjb.symm
            · simp only [if_neg hia, if_pos hib, if_neg hja, if_neg hjb] at hij
              exact absurd (hσ.1 a j hij).symm hja
        · by_cases hja : j = a
          · simp only [if_neg hia, if_neg hib, if_pos hja] at hij
            exact absurd (hσ.1 i b hij) hib
          · by_cases hjb : j = b
            · simp only [if_neg hia, if_neg hib, if_neg hja, if_pos hjb] at hij
              exact absurd (hσ.1 i a hij) hia
            · simp only [if_neg hia, if_neg hib, if_neg hja, if_neg hjb] at hij
              exact hσ.1 i j hij
    · intro y
      obtain ⟨x, hx⟩ := hσ.2 y
      by_cases hxa : x = a
      · subst hxa; exact ⟨b, by unfold swapFun; simp [Ne.symm hab, hx]⟩
      · by_cases hxb : x = b
        · subst hxb; exact ⟨a, by unfold swapFun; simp [hx]⟩
        · exact ⟨x, by unfold swapFun; simp [hxa, hxb, hx]⟩

theorem xor_lt_three_distinct {x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    xor (decide (y < x)) (decide (z < y)) = xor (decide (y < z)) (decide (x < y)) := by
  by_cases h1 : y < x <;> by_cases h2 : z < y <;> by_cases h3 : y < z <;> by_cases h4 : x < y <;>
    simp [h1, h2, h3, h4] <;> omega

theorem invBit_swapFun_lt {n : Nat} {σ : Fin n → Fin n} (hσ : IsBij σ)
    {a b : Fin n} (hab : a.val < b.val) :
    invBit (swapFun σ a b) = xor (invBit σ) true := by
  have hne : a ≠ b := fun h => by subst h; omega
  let P (f : Fin n → Fin n) (i k : Fin n) : Bool := decide (i.val < k.val ∧ (f k).val < (f i).val)
  let σ' := swapFun σ a b
  have hdiff : xor (invBit σ') (invBit σ) = true := by
    unfold invBit
    rw [xorList_flatMap_id, xorList_flatMap_id, ← xorList_map_xor]
    have hinner : ∀ i : Fin n,
        xor (xorList ((List.finRange n).map (fun k => P σ' i k)))
            (xorList ((List.finRange n).map (fun k => P σ i k))) =
        xorList ((List.finRange n).map (fun k => xor (P σ' i k) (P σ i k))) := by
      intro i; rw [xorList_map_xor]
    have hcongr1 : xorList ((List.finRange n).map (fun i =>
          xor (xorList ((List.finRange n).map (fun k => P σ' i k)))
              (xorList ((List.finRange n).map (fun k => P σ i k))))) =
        xorList ((List.finRange n).map (fun i =>
          xorList ((List.finRange n).map (fun k => xor (P σ' i k) (P σ i k))))) :=
      xorList_map_congr (fun i _ => hinner i)
    rw [hcongr1]
    -- Split by grouping each index `m` against `{a, b}`:
    -- Let `Q i k := xor (P σ' i k) (P σ i k)`.
    -- For `i ≠ a, i ≠ b, k ≠ a, k ≠ b`: `Q i k = false`.
    -- For `k = b` and `i = a`: `Q a b = true`.
    -- For `m ∉ {a, b}`, `xor (Q m a) (Q m b) = xor (Q a m) (Q b m)`? Even better:
    -- `xor (xor (Q m a) (Q m b)) (xor (Q a m) (Q b m)) = false`!
    let Qp (i k : Fin n) : Bool := xor (P σ' i k) (P σ i k)
    have hQ_same : ∀ i k : Fin n, i ≠ a → i ≠ b → k ≠ a → k ≠ b → Qp i k = false := by
      intro i k hia hib hka hkb
      have h1 : σ' i = σ i := by simp [σ', swapFun, hia, hib]
      have h2 : σ' k = σ k := by simp [σ', swapFun, hka, hkb]
      simp [Qp, P, h1, h2]
    have hQ_ab : Qp a b = true := by
      have h1 : σ' a = σ b := by simp [σ', swapFun]
      have h2 : σ' b = σ a := by simp [σ', swapFun, hne.symm]
      have hne_val : (σ a).val ≠ (σ b).val := fun h => hne (hσ.1 a b (Fin.ext h))
      simp only [Qp, P, h1, h2, hab, true_and]
      by_cases hlt : (σ a).val < (σ b).val
      · have hgt : ¬ ((σ b).val < (σ a).val) := by omega
        simp [hlt, hgt]
      · have hgt : (σ b).val < (σ a).val := by omega
        simp [hlt, hgt]
    have hQ_diag : ∀ x : Fin n, Qp x x = false := by
      intro x; simp [Qp, P]
    have hQ_ba : Qp b a = false := by
      have hnot : ¬ (b.val < a.val) := by omega
      simp [Qp, P, hnot]
    have hQ_row_m : ∀ m : Fin n, m ≠ a → m ≠ b →
        xorList ((List.finRange n).map (fun k => Qp m k)) = xor (Qp m a) (Qp m b) := by
      intro m hma hmb
      have hcongr : ∀ k ∈ List.finRange n,
          Qp m k = xor (if k = a then Qp m a else false) (if k = b then Qp m b else false) := by
        intro k _
        by_cases hka : k = a
        · subst hka; simp [hne]
        · by_cases hkb : k = b
          · subst hkb; simp [hne.symm]
          · simp [hka, hkb, hQ_same m k hma hmb hka hkb]
      rw [xorList_map_congr hcongr, xorList_map_xor]
      rw [xorList_single_ite (nodup_finRange_kc n) (mem_finRange_kc a),
          xorList_single_ite (nodup_finRange_kc n) (mem_finRange_kc b)]
    -- Rewrite total double XOR as:
    -- row `a` + row `b` + ∑_{m ∉ {a,b}} (Qp m a ^^ Qp m b)
    -- = Qp a b ^^ ∑_{m ∉ {a,b}} (Qp a m ^^ Qp b m ^^ Qp m a ^^ Qp m b)
    have hrow_sum : ∀ f : Fin n → Bool,
        xorList ((List.finRange n).map f) =
          xor (f a) (xor (f b) (xorList ((List.finRange n).map (fun m => if m = a ∨ m = b then false else f m)))) := by
      intro f
      have hcongr : ∀ m ∈ List.finRange n,
          f m = xor (if m = a then f a else false)
                  (xor (if m = b then f b else false)
                       (if m = a ∨ m = b then false else f m)) := by
        intro m _
        by_cases hma : m = a
        · subst hma; simp [hne]
        · by_cases hmb : m = b
          · subst hmb; simp [hne.symm]
          · simp [hma, hmb]
      rw [xorList_map_congr hcongr, xorList_map_xor, xorList_map_xor,
          xorList_single_ite (nodup_finRange_kc n) (mem_finRange_kc a),
          xorList_single_ite (nodup_finRange_kc n) (mem_finRange_kc b)]
    rw [hrow_sum]
    have hrow_a : xorList ((List.finRange n).map (fun k => Qp a k)) =
        xor (Qp a b) (xorList ((List.finRange n).map (fun m => if m = a ∨ m = b then false else Qp a m))) := by
      rw [hrow_sum (fun k => Qp a k), hQ_diag a, false_xor']
    have hrow_b : xorList ((List.finRange n).map (fun k => Qp b k)) =
        xorList ((List.finRange n).map (fun m => if m = a ∨ m = b then false else Qp b m)) := by
      rw [hrow_sum (fun k => Qp b k), hQ_ba, hQ_diag b, false_xor', false_xor']
    have hrest : xorList ((List.finRange n).map (fun m =>
          if m = a ∨ m = b then false else xorList ((List.finRange n).map (fun k => Qp m k)))) =
        xorList ((List.finRange n).map (fun m =>
          if m = a ∨ m = b then false else xor (Qp m a) (Qp m b))) := by
      apply xorList_map_congr
      intro m _
      by_cases h : m = a ∨ m = b
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hma : m ≠ a := fun e => h (Or.inl e)
        have hmb : m ≠ b := fun e => h (Or.inr e)
        exact hQ_row_m m hma hmb
    rw [hrow_a, hrow_b, hrest, hQ_ab]
    have hcomb : ∀ x y z : Bool, xor (xor true x) (xor y z) = xor true (xor x (xor y z)) := by
      intro x y z; cases x <;> cases y <;> cases z <;> rfl
    rw [hcomb, ← xorList_map_xor, ← xorList_map_xor]
    have hzero_m : ∀ m ∈ List.finRange n,
        xor (if m = a ∨ m = b then false else Qp a m)
          (xor (if m = a ∨ m = b then false else Qp b m)
               (if m = a ∨ m = b then false else xor (Qp m a) (Qp m b))) = false := by
      intro m _
      by_cases h : m = a ∨ m = b
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hma : m ≠ a := fun e => h (Or.inl e)
        have hmb : m ≠ b := fun e => h (Or.inr e)
        have h1 : σ' a = σ b := by simp [σ', swapFun]
        have h2 : σ' b = σ a := by simp [σ', swapFun, hne.symm]
        have h3 : σ' m = σ m := by simp [σ', swapFun, hma, hmb]
        by_cases hlt_a : m.val < a.val
        · have hlt_b : m.val < b.val := by omega
          have hna : ¬ (a.val < m.val) := by omega
          have hnb : ¬ (b.val < m.val) := by omega
          dsimp only [Qp, P]
          simp only [h1, h2, h3, hlt_a, hlt_b, hna, hnb, true_and, false_and, decide_false, false_xor']
          generalize decide ((σ b).val < (σ m).val) = u
          generalize decide ((σ a).val < (σ m).val) = v
          cases u <;> cases v <;> rfl
        · by_cases hlt_b : m.val < b.val
          · have hgt_a : a.val < m.val := by
              have : m.val ≠ a.val := fun e => hma (Fin.ext e); omega
            have hnb : ¬ (b.val < m.val) := by omega
            dsimp only [Qp, P]
            simp only [h1, h2, h3, hlt_a, hlt_b, hgt_a, hnb, true_and, false_and, decide_false, false_xor', xor_false']
            have hx1 : (σ a).val ≠ (σ m).val := fun e => hma.symm (hσ.1 a m (Fin.ext e))
            have hx2 : (σ a).val ≠ (σ b).val := fun e => hne (hσ.1 a b (Fin.ext e))
            have hx3 : (σ m).val ≠ (σ b).val := fun e => hmb (hσ.1 m b (Fin.ext e))
            have h3way := xor_lt_three_distinct hx1 hx2 hx3
            generalize decide ((σ m).val < (σ a).val) = c1 at h3way ⊢
            generalize decide ((σ b).val < (σ m).val) = c2 at h3way ⊢
            generalize decide ((σ m).val < (σ b).val) = c3 at h3way ⊢
            generalize decide ((σ a).val < (σ m).val) = c4 at h3way ⊢
            revert h3way
            cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide
          · have hgt_a : a.val < m.val := by
              have : m.val ≠ a.val := fun e => hma (Fin.ext e); omega
            have hgt_b : b.val < m.val := by
              have : m.val ≠ b.val := fun e => hmb (Fin.ext e); omega
            dsimp only [Qp, P]
            simp only [h1, h2, h3, hlt_a, hlt_b, hgt_a, hgt_b, true_and, false_and, decide_false, xor_false']
            generalize decide ((σ m).val < (σ b).val) = u
            generalize decide ((σ m).val < (σ a).val) = v
            cases u <;> cases v <;> rfl
    rw [xorList_map_congr hzero_m, xorList_map_const_false]
    rfl
  generalize invBit σ' = x at hdiff ⊢
  generalize invBit σ = y at hdiff ⊢
  cases x <;> cases y <;> simp_all

theorem invBit_swapFun {n : Nat} {σ : Fin n → Fin n} (hσ : IsBij σ)
    {a b : Fin n} (hab : a ≠ b) :
    invBit (swapFun σ a b) = xor (invBit σ) true := by
  by_cases hlt : a.val < b.val
  · exact invBit_swapFun_lt hσ hlt
  · have hgt : b.val < a.val := by
      have : a.val ≠ b.val := fun e => hab (Fin.ext e); omega
    rw [swapFun_comm]
    exact invBit_swapFun_lt hσ hgt

/-- Cyclic right-shift of `σ` along a nodup list `cyc`:
    moves `σ cyc[t]` to position `cyc[(t+1) % k]`, leaving all `x ∉ cyc` fixed. -/
def shiftRight {n : Nat} (σ : Fin n → Fin n) : List (Fin n) → (Fin n → Fin n)
  | [] => σ
  | [_] => σ
  | a :: b :: rest => swapFun (shiftRight σ (b :: rest)) a b

theorem shiftRight_bij {n : Nat} {σ : Fin n → Fin n} (hσ : IsBij σ) (cyc : List (Fin n)) :
    IsBij (shiftRight σ cyc) := by
  induction cyc with
  | nil => exact hσ
  | cons a t ih =>
    cases t with
    | nil => exact hσ
    | cons b rest => exact swapFun_bij ih a b

theorem invBit_shiftRight {n : Nat} {σ : Fin n → Fin n} (hσ : IsBij σ)
    {cyc : List (Fin n)} (hnod : cyc.Nodup) (hne : cyc ≠ []) :
    invBit (shiftRight σ cyc) = xor (invBit σ) (decide ((cyc.length - 1) % 2 = 1)) := by
  induction cyc with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => simp [shiftRight]
    | cons b rest =>
      rcases List.nodup_cons.mp hnod with ⟨ha_not, htail_nod⟩
      have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
      simp only [shiftRight]
      rw [invBit_swapFun (shiftRight_bij hσ (b :: rest)) hab, ih htail_nod (by simp)]
      simp only [List.length_cons]
      have hm := Nat.mod_two_eq_zero_or_one rest.length
      rcases hm with h | h
      · have h1 : (rest.length + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : (rest.length + 1) % 2 = 0 := by omega
        simp [h, h1]

theorem shiftRight_not_mem {n : Nat} (σ : Fin n → Fin n) {cyc : List (Fin n)} {x : Fin n}
    (hx : x ∉ cyc) : shiftRight σ cyc x = σ x := by
  induction cyc with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b rest =>
      have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
      have hxb : x ≠ b := fun h => hx (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))
      have hxt : x ∉ b :: rest := fun h => hx (List.mem_cons_of_mem a h)
      simp only [shiftRight, swapFun, if_neg hxa, if_neg hxb]
      exact ih hxt

theorem shiftRight_spec {n : Nat} (σ : Fin n → Fin n) {cyc : List (Fin n)} (hnod : cyc.Nodup) :
    ∀ t (ht : t < cyc.length),
      shiftRight σ cyc (cyc[(t + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ht))) =
        σ cyc[t] := by
  induction cyc with
  | nil => intro t ht; simp at ht
  | cons a l ih =>
    cases l with
    | nil =>
      intro t ht
      have ht0 : t = 0 := by simp at ht; omega
      subst ht0; simp [shiftRight]
    | cons b rest =>
      rcases List.nodup_cons.mp hnod with ⟨ha_not, htail_nod⟩
      have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
      intro t ht
      cases t with
      | zero =>
        have hmod : (0 + 1) % (a :: b :: rest).length = 1 := Nat.mod_eq_of_lt (by simp)
        simp only [hmod, List.getElem_cons_succ, List.getElem_cons_zero, shiftRight, swapFun,
          if_neg hab.symm, ↓reduceIte]
        exact shiftRight_not_mem σ ha_not
      | succ t' =>
        have ht' : t' < (b :: rest).length := by simp at ht ⊢; omega
        by_cases hlast : t' + 1 < (b :: rest).length
        · have hmod : (t' + 1 + 1) % (a :: b :: rest).length = t' + 2 := Nat.mod_eq_of_lt (by simp at hlast ⊢; omega)
          simp only [hmod, List.getElem_cons_succ, shiftRight, swapFun]
          have hne_a : rest[t']'(by simp at hlast; omega) ≠ a := fun h =>
            ha_not (h ▸ List.mem_cons_of_mem b (List.getElem_mem _))
          have hne_b : rest[t']'(by simp at hlast; omega) ≠ b := by
            rcases List.nodup_cons.mp htail_nod with ⟨hb_not, _⟩
            exact fun h => hb_not (h ▸ List.getElem_mem _)
          rw [if_neg hne_a, if_neg hne_b]
          have hmod_t : (t' + 1) % (b :: rest).length = t' + 1 := Nat.mod_eq_of_lt hlast
          have hih := ih htail_nod t' ht'
          simp only [hmod_t, List.getElem_cons_succ] at hih
          exact hih
        · have hmod : (t' + 1 + 1) % (a :: b :: rest).length = 0 := by
            have : t' + 1 + 1 = (a :: b :: rest).length := by simp at ht hlast ⊢; omega
            rw [this, Nat.mod_self]
          simp only [hmod, List.getElem_cons_zero, List.getElem_cons_succ, shiftRight, swapFun, ↓reduceIte]
          have hmod_t : (t' + 1) % (b :: rest).length = 0 := by
            have : t' + 1 = (b :: rest).length := by omega
            rw [this, Nat.mod_self]
          have hih := ih htail_nod t' ht'
          simp only [hmod_t, List.getElem_cons_zero] at hih
          exact hih

/-! ## Section 6: Bijection between valid bipartite bijections and `matchingEnum V` -/

def isValidBij (V : List Cell) (hm : (blackCells V).length = (whiteCells V).length)
    (σ : Fin (blackCells V).length → Fin (blackCells V).length) : Bool :=
  (List.finRange (blackCells V).length).all (fun i =>
    adjacent (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)))

def normDomino (p q : Cell) : Cell × Cell :=
  if cellLe p q then (p, q) else (q, p)

theorem normDomino_le (p q : Cell) : cellLe (normDomino p q).1 (normDomino p q).2 = true := by
  unfold normDomino
  cases h : cellLe p q
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases cellLe_total p q with hp | hq
    · rw [h] at hp; contradiction
    · exact hq
  · simp [h]

theorem normDomino_adj {p q : Cell} (h : adjacent p q = true) :
    adjacent (normDomino p q).1 (normDomino p q).2 = true := by
  unfold normDomino
  cases cellLe p q
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [adjacent_comm]; exact h
  · simp [h]

theorem normDomino_cells_perm (p q : Cell) :
    (dominoCells (normDomino p q)).Perm [p, q] := by
  unfold normDomino dominoCells
  cases cellLe p q
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact List.Perm.swap p q []
  · simp only [↓reduceIte]; exact List.Perm.refl _

theorem normDomino_eq_iff {p₁ q₁ p₂ q₂ : Cell} (h1 : isBlack p₁ = true) (h2 : isBlack q₁ = false)
    (h3 : isBlack p₂ = true) (h4 : isBlack q₂ = false) :
    normDomino p₁ q₁ = normDomino p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ := by
  constructor
  · intro heq
    have hperm : [p₁, q₁].Perm [p₂, q₂] :=
      (normDomino_cells_perm p₁ q₁).symm.trans (heq ▸ normDomino_cells_perm p₂ q₂)
    have hp1 : p₁ ∈ [p₂, q₂] := hperm.mem_iff.mp (by simp)
    have hq1 : q₁ ∈ [p₂, q₂] := hperm.mem_iff.mp (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hq1
    rcases hp1 with rfl | rfl
    · rcases hq1 with rfl | rfl
      · rw [h1] at h2; contradiction
      · exact ⟨rfl, rfl⟩
    · rw [h4] at h1; contradiction
  · rintro ⟨rfl, rfl⟩; rfl

/-- Insertion sort on `Tiling` by `cellLt ·.1 ·.1`. -/
private def insertDominoK (d : Cell × Cell) : Tiling → Tiling
  | [] => [d]
  | e :: es => if cellLt d.1 e.1 then d :: e :: es else e :: insertDominoK d es

private def sortTilingK : Tiling → Tiling
  | [] => []
  | d :: ds => insertDominoK d (sortTilingK ds)

private theorem insertDominoK_perm (d : Cell × Cell) (l : Tiling) :
    (insertDominoK d l).Perm (d :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons e es ih =>
    simp only [insertDominoK]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons e ih).trans (List.Perm.swap d e es)

private theorem sortTilingK_perm (l : Tiling) : (sortTilingK l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons d ds ih => exact (insertDominoK_perm d (sortTilingK ds)).trans (List.Perm.cons d ih)

private theorem insertDominoK_sorted {d : Cell × Cell} {l : Tiling}
    (hs : l.Pairwise (fun a b => cellLt a.1 b.1 = true))
    (hne : ∀ e ∈ l, d.1 ≠ e.1) :
    (insertDominoK d l).Pairwise (fun a b => cellLt a.1 b.1 = true) := by
  induction l with
  | nil => simp [insertDominoK]
  | cons e es ih =>
    simp only [insertDominoK]
    rcases List.pairwise_cons.mp hs with ⟨he_lt, hes⟩
    by_cases hlt : cellLt d.1 e.1 = true
    · rw [if_pos hlt]
      apply List.pairwise_cons.mpr
      refine ⟨?_, List.pairwise_cons.mpr ⟨he_lt, hes⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hlt
      · exact cellLt_trans hlt (he_lt x hxs)
    · rw [if_neg hlt]
      have hed : cellLt e.1 d.1 = true := by
        have hd_ne : d.1 ≠ e.1 := hne e (by simp)
        rcases cellLe_total d.1 e.1 with h1 | h2
        · exfalso; exact hlt ((cellLt_iff_le_ne d.1 e.1).mpr ⟨h1, hd_ne⟩)
        · exact (cellLt_iff_le_ne e.1 d.1).mpr ⟨h2, hd_ne.symm⟩
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih hes (fun x hx => hne x (List.mem_cons_of_mem e hx))⟩
      intro x hx
      have hmem := (insertDominoK_perm d es).mem_iff.mp hx
      rcases List.mem_cons.mp hmem with rfl | hxs
      · exact hed
      · exact he_lt x hxs

private theorem sortTilingK_sorted {l : Tiling} (hdisj : (l.map Prod.fst).Nodup) :
    (sortTilingK l).Pairwise (fun a b => cellLt a.1 b.1 = true) := by
  induction l with
  | nil => simp [sortTilingK]
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hdisj
    apply insertDominoK_sorted (ih hdisj.2)
    intro e he hEq
    have he' : e ∈ ds := (sortTilingK_perm ds).mem_iff.mp he
    exact hdisj.1 (List.mem_map.mpr ⟨e, he', hEq.symm⟩)

theorem canonicalMatching_ext {V : List Cell} {m₁ m₂ : Tiling}
    (h1 : CanonicalMatching V m₁) (h2 : CanonicalMatching V m₂)
    (heq : ∀ d, d ∈ m₁ ↔ d ∈ m₂) : m₁ = m₂ := by
  have hp : m₁.Perm m₂ := perm_of_nodup_mem_iff_kc h1.nodup h2.nodup heq
  have haux : ∀ (a b : Tiling), a.Perm b →
      a.Pairwise (fun x y => cellLt x.1 y.1 = true) →
      b.Pairwise (fun x y => cellLt x.1 y.1 = true) → a = b := by
    intro a
    induction a with
    | nil => intro b hab _ _; exact List.Perm.nil_eq hab
    | cons x xs ih =>
      intro b hab ha hb
      cases b with
      | nil => exact absurd hab.symm (by simp)
      | cons y ys =>
        have hxy : x = y := by
          by_cases h : x = y
          · exact h
          · exfalso
            have hx_in : x ∈ ys := by
              have := hab.mem_iff.mp (by simp : x ∈ x :: xs)
              exact (List.mem_cons.mp this).resolve_left h
            have hy_in : y ∈ xs := by
              have := hab.mem_iff.mpr (by simp : y ∈ y :: ys)
              exact (List.mem_cons.mp this).resolve_left (Ne.symm h)
            have hlt1 : cellLt x.1 y.1 = true := (List.pairwise_cons.mp ha).1 y hy_in
            have hlt2 : cellLt y.1 x.1 = true := (List.pairwise_cons.mp hb).1 x hx_in
            exact cellLt_ne (cellLt_trans hlt1 hlt2) rfl
        subst hxy
        congr 1
        exact ih ys ((List.perm_cons x).mp hab) (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2
  exact haux m₁ m₂ hp h1.sorted h2.sorted

def tilingOfBij (V : List Cell) (hm : (blackCells V).length = (whiteCells V).length)
    (σ : Fin (blackCells V).length → Fin (blackCells V).length) : Tiling :=
  sortTilingK ((List.finRange (blackCells V).length).map (fun i =>
    normDomino (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt))))

theorem tilingCells_perm_of_perm {m₁ m₂ : Tiling} (h : m₁.Perm m₂) :
    (tilingCells m₁).Perm (tilingCells m₂) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons d _ ih => simp only [tilingCells_cons]; exact List.Perm.cons d.1 (List.Perm.cons d.2 ih)
  | swap x y l =>
    simp only [tilingCells_cons]
    have h1 : (y.1 :: y.2 :: x.1 :: x.2 :: tilingCells l).Perm
        (([y.1, y.2] ++ [x.1, x.2]) ++ tilingCells l) := List.Perm.refl _
    have h2 : (([y.1, y.2] ++ [x.1, x.2]) ++ tilingCells l).Perm
        (([x.1, x.2] ++ [y.1, y.2]) ++ tilingCells l) := List.perm_append_comm.append_right _
    exact h1.trans h2
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem tilingOfBij_canonical {V : List Cell} (hV : V.Nodup)
    (hm : (blackCells V).length = (whiteCells V).length)
    {σ : Fin (blackCells V).length → Fin (blackCells V).length}
    (hbij : IsBij σ) (hval : isValidBij V hm σ = true) :
    CanonicalMatching V (tilingOfBij V hm σ) := by
  let m := (blackCells V).length
  let raw : Tiling := (List.finRange m).map (fun i =>
    normDomino (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)))
  have hperm_raw : (tilingOfBij V hm σ).Perm raw := sortTilingK_perm raw
  have hraw_adj : ∀ i : Fin m,
      adjacent (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)) = true := by
    intro i
    have hall := List.all_eq_true.mp hval
    exact hall i (mem_finRange_kc i)
  have hraw_covers : (tilingCells raw).Perm V := by
    have h1 : (tilingCells raw).Perm
        (((List.finRange m).map (fun i => (blackCells V)[i.val])) ++
         ((List.finRange m).map (fun i => (whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)))) := by
      have hgen : ∀ (l : List (Fin m)),
          (tilingCells (l.map (fun i =>
            normDomino (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt))))).Perm
          (l.map (fun i => (blackCells V)[i.val]) ++
           l.map (fun i => (whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt))) := by
        intro l
        induction l with
        | nil => exact List.Perm.refl _
        | cons i ls ih =>
          simp only [List.map_cons, tilingCells_cons]
          have hpair : ([ (normDomino (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt))).1,
                          (normDomino (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt))).2 ]).Perm
              [(blackCells V)[i.val], (whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)] :=
            normDomino_cells_perm _ _
          have ha := hpair.append ih
          have hb : ([(blackCells V)[i.val], (whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)] ++
              (ls.map (fun j => (blackCells V)[j.val]) ++
               ls.map (fun j => (whiteCells V)[(σ j).val]'(hm ▸ (σ j).isLt)))).Perm
              (((blackCells V)[i.val] :: ls.map (fun j => (blackCells V)[j.val])) ++
               ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt) :: ls.map (fun j => (whiteCells V)[(σ j).val]'(hm ▸ (σ j).isLt)))) := by
            simp only [List.cons_append, List.nil_append]
            exact List.Perm.cons _ List.perm_middle.symm
          exact ha.trans hb
      exact hgen (List.finRange m)
    have hB_eq : (List.finRange m).map (fun i => (blackCells V)[i.val]) = blackCells V := by
      apply List.ext_getElem
      · simp [m]
      · intro i h1 h2; simp [Fin.cast]
    have hW_perm : ((List.finRange m).map (fun i => (whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt))).Perm (whiteCells V) := by
      have hmap : (List.finRange m).map (fun i => (whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)) =
          ((List.finRange m).map σ).map (fun j => (whiteCells V)[j.val]'(hm ▸ j.isLt)) := by
        rw [List.map_map]; rfl
      rw [hmap]
      have hp := (perm_map_bij hbij).map (fun j : Fin m => (whiteCells V)[j.val]'(hm ▸ j.isLt))
      have heq : (List.finRange m).map (fun j : Fin m => (whiteCells V)[j.val]'(hm ▸ j.isLt)) = whiteCells V := by
        apply List.ext_getElem
        · simp [m, hm]
        · intro i h1 h2; simp [Fin.cast]
      rwa [heq] at hp
    rw [hB_eq] at h1
    exact (h1.trans (hW_perm.append_left (blackCells V))).trans (perm_black_append_white V).symm
  have hcovers : (tilingCells (tilingOfBij V hm σ)).Perm V :=
    (tilingCells_perm_of_perm hperm_raw).trans hraw_covers
  have hdisj : (tilingCells (tilingOfBij V hm σ)).Nodup := hcovers.nodup_iff.mpr hV
  have hraw_disj : (tilingCells raw).Nodup := hraw_covers.nodup_iff.mpr hV
  have hfst_nodup : (raw.map Prod.fst).Nodup := by
    have haux : ∀ (l : Tiling), (tilingCells l).Nodup → (l.map Prod.fst).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons d ds ih =>
        intro h
        have hc := tilingCells_cons_nodup h
        apply List.nodup_cons.mpr
        refine ⟨?_, ih hc.2.2.2⟩
        intro hm1
        obtain ⟨e, he, heq⟩ := List.mem_map.mp hm1
        exact hc.2.1 (heq ▸ mem_tilingCells he (by simp [dominoCells]))
    exact haux raw hraw_disj
  have hsorted := sortTilingK_sorted hfst_nodup
  have hnod : (tilingOfBij V hm σ).Nodup :=
    hsorted.imp (fun h heq => cellLt_ne h (congrArg Prod.fst heq))
  refine ⟨?_, hnod, hdisj, hcovers, hsorted⟩
  intro d hd
  have hd_raw : d ∈ raw := hperm_raw.mem_iff.mp hd
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd_raw
  have hb_mem : (blackCells V)[i.val] ∈ V := (List.mem_filter.mp (List.getElem_mem _)).1
  have hw_mem : (whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt) ∈ V := (List.mem_filter.mp (List.getElem_mem _)).1
  have hmem_pair : ∀ x ∈ dominoCells (normDomino (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt))), x ∈ V := by
    intro x hx
    have hx' := (normDomino_cells_perm _ _).mem_iff.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    · exact hb_mem
    · exact hw_mem
  refine ⟨⟨hmem_pair _ (by simp [dominoCells]), hmem_pair _ (by simp [dominoCells]),
    normDomino_adj (hraw_adj i)⟩, normDomino_le _ _⟩

theorem tilingOfBij_inj {V : List Cell} (hV : V.Nodup)
    (hm : (blackCells V).length = (whiteCells V).length)
    {σ₁ σ₂ : Fin (blackCells V).length → Fin (blackCells V).length}
    (heq : tilingOfBij V hm σ₁ = tilingOfBij V hm σ₂) : σ₁ = σ₂ := by
  let m := (blackCells V).length
  have hB_nod := blackCells_nodup hV
  have hW_nod := whiteCells_nodup hV
  funext i
  have hmem1 : normDomino (blackCells V)[i.val] ((whiteCells V)[(σ₁ i).val]'(hm ▸ (σ₁ i).isLt)) ∈
      tilingOfBij V hm σ₁ := by
    apply (sortTilingK_perm _).mem_iff.mpr
    exact List.mem_map.mpr ⟨i, mem_finRange_kc i, rfl⟩
  rw [heq] at hmem1
  have hmem2 := (sortTilingK_perm _).mem_iff.mp hmem1
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem2
  have hb1 : isBlack (blackCells V)[i.val] = true := (List.mem_filter.mp (List.getElem_mem _)).2
  have hw1 : isBlack ((whiteCells V)[(σ₁ i).val]'(hm ▸ (σ₁ i).isLt)) = false := by
    have := (List.mem_filter.mp (List.getElem_mem (l := whiteCells V) (n := (σ₁ i).val) (hm ▸ (σ₁ i).isLt))).2
    simpa using this
  have hb2 : isBlack (blackCells V)[j.val] = true := (List.mem_filter.mp (List.getElem_mem _)).2
  have hw2 : isBlack ((whiteCells V)[(σ₂ j).val]'(hm ▸ (σ₂ j).isLt)) = false := by
    have := (List.mem_filter.mp (List.getElem_mem (l := whiteCells V) (n := (σ₂ j).val) (hm ▸ (σ₂ j).isLt))).2
    simpa using this
  have ⟨hbi, hwi⟩ := (normDomino_eq_iff hb2 hw2 hb1 hw1).mp hj
  have hij : j = i := Fin.ext (getElem_inj_of_nodup hB_nod j.isLt i.isLt hbi)
  subst hij
  exact Fin.ext (getElem_inj_of_nodup hW_nod (hm ▸ (σ₁ j).isLt) (hm ▸ (σ₂ j).isLt) hwi.symm)

/-- Given any `CanonicalMatching V M`, extract its bipartite bijection `σ` with `tilingOfBij V hm σ = M`. -/
theorem exists_bij_of_canonicalMatching {V : List Cell} (hV : V.Nodup)
    (hm : (blackCells V).length = (whiteCells V).length)
    {M : Tiling} (hM : CanonicalMatching V M) :
    ∃ σ : Fin (blackCells V).length → Fin (blackCells V).length,
      IsBij σ ∧ isValidBij V hm σ = true ∧ tilingOfBij V hm σ = M := by
  let m := (blackCells V).length
  have hB_nod := blackCells_nodup hV
  have hW_nod := whiteCells_nodup hV
  -- For each black cell `p = (blackCells V)[i]`, find its unique matched white partner in `M`.
  have hmatch : ∀ i : Fin m, ∃ j : Fin m,
      normDomino (blackCells V)[i.val] ((whiteCells V)[j.val]'(hm ▸ j.isLt)) ∈ M ∧
      adjacent (blackCells V)[i.val] ((whiteCells V)[j.val]'(hm ▸ j.isLt)) = true := by
    intro i
    let p := (blackCells V)[i.val]
    have hp_V : p ∈ V := (List.mem_filter.mp (List.getElem_mem _)).1
    have hp_B : isBlack p = true := (List.mem_filter.mp (List.getElem_mem _)).2
    have hp_t : p ∈ tilingCells M := hM.covers.mem_iff.mpr hp_V
    obtain ⟨d, hdM, hpd⟩ := List.mem_flatMap.mp hp_t
    have hdv := hM.valid d hdM
    have hpd' : p = d.1 ∨ p = d.2 := by simpa [dominoCells] using hpd
    rcases hpd' with hp1 | hp2
    · have hq_V : d.2 ∈ V := hdv.1.2.1
      have hadj : adjacent p d.2 = true := hp1 ▸ hdv.1.2.2
      have hq_W : isBlack d.2 = false := isBlack_eq_false_of_adjacent_true hadj hp_B
      have hq_mem : d.2 ∈ whiteCells V := List.mem_filter.mpr ⟨hq_V, by simp [hq_W]⟩
      obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp hq_mem
      refine ⟨⟨j, by omega⟩, ?_, by simpa [hqj] using hadj⟩
      have hnd : normDomino p d.2 = d := by
        unfold normDomino
        have hle : cellLe p d.2 = true := hp1 ▸ hdv.2
        rw [if_pos hle]; exact Prod.ext hp1 rfl
      change normDomino p (whiteCells V)[j] ∈ M
      rw [hqj, hnd]; exact hdM
    · have hq_V : d.1 ∈ V := hdv.1.1
      have hadj : adjacent p d.1 = true := by rw [adjacent_comm]; exact hp2 ▸ hdv.1.2.2
      have hq_W : isBlack d.1 = false := isBlack_eq_false_of_adjacent_true hadj hp_B
      have hq_mem : d.1 ∈ whiteCells V := List.mem_filter.mpr ⟨hq_V, by simp [hq_W]⟩
      obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp hq_mem
      refine ⟨⟨j, by omega⟩, ?_, by simpa [hqj] using hadj⟩
      have hnd : normDomino p d.1 = d := by
        unfold normDomino
        have hne : p ≠ d.1 := adjacent_ne hadj
        have hle_rev : cellLe d.1 p = true := hp2 ▸ hdv.2
        have hnot : cellLe p d.1 = false := by
          cases h : cellLe p d.1
          · rfl
          · exact absurd (cellLe_antisymm h hle_rev) hne
        rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Prod.ext rfl hp2
      change normDomino p (whiteCells V)[j] ∈ M
      rw [hqj, hnd]; exact hdM
  let σ : Fin m → Fin m := fun i => Classical.choose (hmatch i)
  have hσ_spec : ∀ i : Fin m,
      normDomino (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)) ∈ M ∧
      adjacent (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)) = true :=
    fun i => Classical.choose_spec (hmatch i)
  have hval : isValidBij V hm σ = true := by
    unfold isValidBij
    exact List.all_eq_true.mpr (fun i _ => (hσ_spec i).2)
  have hinj : ∀ i₁ i₂, σ i₁ = σ i₂ → i₁ = i₂ := by
    intro i₁ i₂ heq
    by_cases h : i₁ = i₂
    · exact h
    · exfalso
      let w := (whiteCells V)[(σ i₁).val]'(hm ▸ (σ i₁).isLt)
      let d₁ := normDomino (blackCells V)[i₁.val] w
      let d₂ := normDomino (blackCells V)[i₂.val] ((whiteCells V)[(σ i₂).val]'(hm ▸ (σ i₂).isLt))
      have hd1 : d₁ ∈ M := (hσ_spec i₁).1
      have hd2 : d₂ ∈ M := (hσ_spec i₂).1
      have hne_d : d₁ ≠ d₂ := by
        intro hdeq
        have hb1 : isBlack (blackCells V)[i₁.val] = true := (List.mem_filter.mp (List.getElem_mem _)).2
        have hb2 : isBlack (blackCells V)[i₂.val] = true := (List.mem_filter.mp (List.getElem_mem _)).2
        have hw1 : isBlack w = false := by
          have := (List.mem_filter.mp (List.getElem_mem (l := whiteCells V) (n := (σ i₁).val) (hm ▸ (σ i₁).isLt))).2
          simpa using this
        have hw2 : isBlack ((whiteCells V)[(σ i₂).val]'(hm ▸ (σ i₂).isLt)) = false := by
          have := (List.mem_filter.mp (List.getElem_mem (l := whiteCells V) (n := (σ i₂).val) (hm ▸ (σ i₂).isLt))).2
          simpa using this
        have ⟨hbi, _⟩ := (normDomino_eq_iff hb1 hw1 hb2 hw2).mp hdeq
        exact h (Fin.ext (getElem_inj_of_nodup hB_nod i₁.isLt i₂.isLt hbi))
      -- Both `d₁` and `d₂` contain `w`, contradicting `hM.disjoint`!
      have hw_d1 : w ∈ dominoCells d₁ := (normDomino_cells_perm _ _).mem_iff.mpr (by simp)
      have hw_d2 : w ∈ dominoCells d₂ := by
        have : w = (whiteCells V)[(σ i₂).val]'(hm ▸ (σ i₂).isLt) := by simp [w, heq]
        rw [this]
        exact (normDomino_cells_perm _ _).mem_iff.mpr (by simp)
      -- Two distinct dominoes in `M` cannot share cell `w`
      have hno_share : ∀ (L : Tiling), (tilingCells L).Nodup → ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ →
          ∀ x, x ∈ dominoCells e₁ → x ∉ dominoCells e₂ := by
        intro L
        induction L with
        | nil => intro _ _ h; simp at h
        | cons e es ih =>
          intro hnod e₁ he1 e₂ he2 hne x hx1 hx2
          have hc := tilingCells_cons_nodup hnod
          rcases List.mem_cons.mp he1 with rfl | he1' <;> rcases List.mem_cons.mp he2 with rfl | he2'
          · exact hne rfl
          · have hxt : x ∈ tilingCells es := mem_tilingCells he2' hx2
            simp only [dominoCells, List.mem_cons, List.not_mem_nil, or_false] at hx1
            rcases hx1 with rfl | rfl
            · exact hc.2.1 hxt
            · exact hc.2.2.1 hxt
          · have hxt : x ∈ tilingCells es := mem_tilingCells he1' hx1
            simp only [dominoCells, List.mem_cons, List.not_mem_nil, or_false] at hx2
            rcases hx2 with rfl | rfl
            · exact hc.2.1 hxt
            · exact hc.2.2.1 hxt
          · exact ih hc.2.2.2 e₁ he1' e₂ he2' hne x hx1 hx2
      exact hno_share M hM.disjoint d₁ hd1 d₂ hd2 hne_d w hw_d1 hw_d2
  have hsurj : ∀ y : Fin m, ∃ x : Fin m, σ x = y := by
    -- Pigeonhole on `Fin m`: injective `(List.finRange m).map σ` is a nodup list of length `m` in `Fin m`
    have hnod_img : ((List.finRange m).map σ).Nodup := nodup_map_of_injective hinj (nodup_finRange_kc m)
    intro y
    apply Classical.byContradiction
    intro hnot
    have hy_not : y ∉ (List.finRange m).map σ := by
      intro hm1; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm1; exact hnot ⟨x, rfl⟩
    have hnod_ext : (y :: (List.finRange m).map σ).Nodup := List.nodup_cons.mpr ⟨hy_not, hnod_img⟩
    -- Every element of `y :: map σ` lies in `finRange m`, so its length ≤ `m`!
    have hsub : ∀ (l₁ l₂ : List (Fin m)), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _; simp
      | cons a as ih =>
        intro l₂ hna hsub
        rcases List.nodup_cons.mp hna with ⟨ha_not, has⟩
        have ha_in : a ∈ l₂ := hsub a (by simp)
        have hperm := List.perm_cons_erase ha_in
        have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
          intro x hx
          have hne : x ≠ a := fun h => ha_not (h ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
        have hle := ih (l₂.erase a) has hsub'
        have hlen := hperm.length_eq
        simp only [List.length_cons] at hlen ⊢
        omega
    have hle := hsub (y :: (List.finRange m).map σ) (List.finRange m) hnod_ext (fun x _ => mem_finRange_kc x)
    simp at hle; omega
  have hbij : IsBij σ := ⟨hinj, hsurj⟩
  have hcm := tilingOfBij_canonical hV hm hbij hval
  refine ⟨σ, hbij, hval, ?_⟩
  apply canonicalMatching_ext hcm hM
  intro d
  constructor
  · intro hd
    have hd' := (sortTilingK_perm _).mem_iff.mp hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd'
    exact (hσ_spec i).1
  · intro hdM
    have hdv := hM.valid d hdM
    -- One endpoint of `d` is black
    have hex_B : ∃ i : Fin m, (blackCells V)[i.val] = d.1 ∨ (blackCells V)[i.val] = d.2 := by
      cases hb1 : isBlack d.1
      · have hb2 : isBlack d.2 = true := isBlack_eq_true_of_adjacent_false hdv.1.2.2 hb1
        have hmem : d.2 ∈ blackCells V := List.mem_filter.mpr ⟨hdv.1.2.1, hb2⟩
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨i, hi⟩, Or.inr heq⟩
      · have hmem : d.1 ∈ blackCells V := List.mem_filter.mpr ⟨hdv.1.1, hb1⟩
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨i, hi⟩, Or.inl heq⟩
    obtain ⟨i, hi_eq⟩ := hex_B
    let d' := normDomino (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt))
    have hd'_M : d' ∈ M := (hσ_spec i).1
    have hdd' : d = d' := by
      apply Classical.byContradiction
      intro hne
      have hb_in_d : (blackCells V)[i.val] ∈ dominoCells d := by
        rcases hi_eq with h1 | h2
        · simp [dominoCells, h1]
        · simp [dominoCells, h2]
      have hb_in_d' : (blackCells V)[i.val] ∈ dominoCells d' :=
        (normDomino_cells_perm _ _).mem_iff.mpr (by simp)
      have hno_share : ∀ (L : Tiling), (tilingCells L).Nodup → ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ →
          ∀ x, x ∈ dominoCells e₁ → x ∉ dominoCells e₂ := by
        intro L
        induction L with
        | nil => intro _ _ h; simp at h
        | cons e es ih =>
          intro hnod e₁ he1 e₂ he2 hne x hx1 hx2
          have hc := tilingCells_cons_nodup hnod
          rcases List.mem_cons.mp he1 with rfl | he1' <;> rcases List.mem_cons.mp he2 with rfl | he2'
          · exact hne rfl
          · have hxt : x ∈ tilingCells es := mem_tilingCells he2' hx2
            simp only [dominoCells, List.mem_cons, List.not_mem_nil, or_false] at hx1
            rcases hx1 with rfl | rfl
            · exact hc.2.1 hxt
            · exact hc.2.2.1 hxt
          · have hxt : x ∈ tilingCells es := mem_tilingCells he1' hx1
            simp only [dominoCells, List.mem_cons, List.not_mem_nil, or_false] at hx2
            rcases hx2 with rfl | rfl
            · exact hc.2.1 hxt
            · exact hc.2.2.1 hxt
          · exact ih hc.2.2.2 e₁ he1' e₂ he2' hne x hx1 hx2
      exact hno_share M hM.disjoint d hdM d' hd'_M hne _ hb_in_d hb_in_d'
    rw [hdd']
    apply (sortTilingK_perm _).mem_iff.mpr
    exact List.mem_map.mpr ⟨i, mem_finRange_kc i, rfl⟩

theorem validBijs_length_eq_tilingCount {V : List Cell}
    (hs : V.Pairwise (fun a b => cellLt a b = true))
    (hm : (blackCells V).length = (whiteCells V).length) :
    ((allBijs (blackCells V).length).filter (isValidBij V hm)).length = TilingCount V := by
  have hV : V.Nodup := hs.imp (fun h => cellLt_ne h)
  let L := (allBijs (blackCells V).length).filter (isValidBij V hm)
  let R := matchingEnum V
  have hL_nod : L.Nodup := (allBijs_nodup _).filter _
  have hR_nod : R.Nodup := matchingEnum_nodup hs
  have hmap_nod : (L.map (tilingOfBij V hm)).Nodup :=
    nodup_map_of_injective (fun _ _ h => tilingOfBij_inj hV hm h) hL_nod
  have hperm : (L.map (tilingOfBij V hm)).Perm R := by
    apply perm_of_nodup_mem_iff_kc hmap_nod hR_nod
    intro M
    constructor
    · intro hM
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hM
      obtain ⟨hσ_all, hσ_val⟩ := List.mem_filter.mp hσ
      exact matchingEnum_complete hs (tilingOfBij_canonical hV hm (allBijs_bij hσ_all) hσ_val)
    · intro hM
      have hcm := matchingEnum_sound hs hM
      obtain ⟨σ, hbij, hval, hEq⟩ := exists_bij_of_canonicalMatching hV hm hcm
      exact List.mem_map.mpr ⟨σ, List.mem_filter.mpr ⟨mem_allBijs_of_bij hbij, hval⟩, hEq⟩
  have hlen := hperm.length_eq
  rw [List.length_map] at hlen
  exact hlen

/-! ## Section 7: Sign agreement of all valid bipartite matchings via `kasteleyn_cycle_parity` -/

def matchEdgeBit (V : List Cell) (hm : (blackCells V).length = (whiteCells V).length)
    (σ : Fin (blackCells V).length → Fin (blackCells V).length) : Bool :=
  xorList ((List.finRange (blackCells V).length).map (fun i =>
    kasteleynBit V (edgeOfCells (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)))))

def matchSignBit (V : List Cell) (hm : (blackCells V).length = (whiteCells V).length)
    (σ : Fin (blackCells V).length → Fin (blackCells V).length) : Bool :=
  xor (invBit σ) (matchEdgeBit V hm σ)

theorem validBij_term_eq (V : List Cell) (hm : (blackCells V).length = (whiteCells V).length)
    {σ : Fin (blackCells V).length → Fin (blackCells V).length}
    (hval : isValidBij V hm σ = true) :
    bitSign (invBit σ) * Matrix.prod (fun i => kasteleynMat V hm i (σ i)) =
      bitSign (matchSignBit V hm σ) := by
  unfold matchSignBit matchEdgeBit
  rw [bitSign_xor]
  congr 1
  have hadj : ∀ i : Fin (blackCells V).length,
      adjacent (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)) = true :=
    fun i => List.all_eq_true.mp hval i (mem_finRange_kc i)
  have hprod : ∀ (l : List (Fin (blackCells V).length)) (f : Fin (blackCells V).length → Bool),
      l.foldr (fun i p => bitSign (f i) * p) 1 = bitSign (xorList (l.map f)) := by
    intro l f
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.foldr_cons, List.map_cons, xorList_cons, ih, bitSign_xor]
  unfold Matrix.prod
  have hcongr : (List.finRange (blackCells V).length).foldr
        (fun i p => kasteleynMat V hm i (σ i) * p) 1 =
      (List.finRange (blackCells V).length).foldr
        (fun i p => bitSign (kasteleynBit V (edgeOfCells (blackCells V)[i.val]
          ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)))) * p) 1 := by
    have haux : ∀ l : List (Fin (blackCells V).length),
        l.foldr (fun i p => kasteleynMat V hm i (σ i) * p) 1 =
        l.foldr (fun i p => bitSign (kasteleynBit V (edgeOfCells (blackCells V)[i.val]
          ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)))) * p) 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons i is ih =>
        simp only [List.foldr_cons, ih]
        simp only [kasteleynMat, kasteleynEntry, hadj i, ↓reduceIte]
    exact haux _
  rw [hcongr]
  exact hprod _ _

theorem invalidBij_term_zero (V : List Cell) (hm : (blackCells V).length = (whiteCells V).length)
    {σ : Fin (blackCells V).length → Fin (blackCells V).length}
    (hinv : isValidBij V hm σ = false) :
    bitSign (invBit σ) * Matrix.prod (fun i => kasteleynMat V hm i (σ i)) = 0 := by
  have hex : ∃ i ∈ List.finRange (blackCells V).length,
      adjacent (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt)) = false := by
    apply Classical.byContradiction
    intro hnot
    have hall : isValidBij V hm σ = true := by
      unfold isValidBij
      apply List.all_eq_true.mpr
      intro i hi
      cases h : adjacent (blackCells V)[i.val] ((whiteCells V)[(σ i).val]'(hm ▸ (σ i).isLt))
      · exact absurd ⟨i, hi, h⟩ hnot
      · rfl
    rw [hall] at hinv; contradiction
  obtain ⟨i₀, hi₀, hf⟩ := hex
  have hp0 : Matrix.prod (fun i => kasteleynMat V hm i (σ i)) = 0 := by
    unfold Matrix.prod
    have haux : ∀ (l : List (Fin (blackCells V).length)), i₀ ∈ l →
        l.foldr (fun i p => kasteleynMat V hm i (σ i) * p) 1 = 0 := by
      intro l hmem
      induction l with
      | nil => simp at hmem
      | cons a as ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hmem with rfl | has
        · simp only [kasteleynMat, kasteleynEntry, hf, Bool.false_eq_true, ↓reduceIte]
          domino_ring
        · rw [ih has]; domino_ring
    exact haux _ hi₀
  rw [hp0]; domino_ring

/-- Given a bijection `π` on `Fin m` and `b₀` with `π b₀ ≠ b₀`, build a nodup orbit cycle
    `cyc` starting at `b₀` of length `≥ 2` closed under `π`. -/
theorem exists_orbit_cycle {m : Nat} {π : Fin m → Fin m} (hπ : IsBij π)
    {b₀ : Fin m} (hne : π b₀ ≠ b₀) :
    ∃ cyc : List (Fin m), cyc.Nodup ∧ 2 ≤ cyc.length ∧ b₀ ∈ cyc ∧
      ∀ t (ht : t < cyc.length),
        π cyc[t] = cyc[(t + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ht)) := by
  let iter : Nat → Fin m := iterFun π b₀
  have hiter0 : iter 0 = b₀ := rfl
  have hiterS : ∀ k, iter (k + 1) = π (iter k) := fun _ => rfl
  -- Since `Fin m` is finite, `iter` repeats within `m + 1` steps.
  have hrep : ∃ k : Nat, 1 ≤ k ∧ iter k = b₀ := by
    -- Find two distinct indices `i < j ≤ m` with `iter i = iter j` by pigeonhole.
    have hex_pair : ∃ i j : Nat, i < j ∧ iter i = iter j := by
      apply Classical.byContradiction
      intro hno
      have hnod : ((List.range (m + 1)).map iter).Nodup := by
        apply nodup_map_of_injective _ List.nodup_range
        intro a b hab
        apply Classical.byContradiction
        intro hne_ab
        by_cases hlt : a < b
        · exact hno ⟨a, b, hlt, hab⟩
        · exact hno ⟨b, a, by omega, hab.symm⟩
      have hsub : ∀ (l₁ l₂ : List (Fin m)), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
        intro l₁
        induction l₁ with
        | nil => intro _ _ _; simp
        | cons a as ih =>
          intro l₂ hna hs
          rcases List.nodup_cons.mp hna with ⟨ha_not, has⟩
          have ha_in : a ∈ l₂ := hs a (by simp)
          have hperm := List.perm_cons_erase ha_in
          have hle := ih (l₂.erase a) has (fun x hx =>
            (List.mem_erase_of_ne (fun h => ha_not (by rw [← h]; exact hx))).mpr (hs x (List.mem_cons_of_mem a hx)))
          have hlen := hperm.length_eq
          simp only [List.length_cons] at hlen ⊢
          omega
      have hle := hsub ((List.range (m + 1)).map iter) (List.finRange m) hnod (fun x _ => mem_finRange_kc x)
      simp at hle; omega
    obtain ⟨i, j, hij, hEq⟩ := hex_pair
    -- Pull back `i` steps using injectivity of `π`:
    have hcancel : ∀ s a b, iter (a + s) = iter (b + s) → iter a = iter b := by
      intro s
      induction s with
      | zero => intro a b h; simpa using h
      | succ s ih =>
        intro a b h
        apply ih
        rw [Nat.add_succ, Nat.add_succ] at h
        exact hπ.1 _ _ h
    refine ⟨j - i, by omega, ?_⟩
    symm
    exact hcancel i 0 (j - i) (by simpa [Nat.zero_add, show j - i + i = j by omega] using hEq)
  -- Pick minimal `k ≥ 1` with `iter k = b₀`
  have hmin : ∀ N : Nat, (∃ k, 1 ≤ k ∧ k ≤ N ∧ iter k = b₀) →
      ∃ k, 1 ≤ k ∧ iter k = b₀ ∧ ∀ s, 1 ≤ s → s < k → iter s ≠ b₀ := by
    intro N
    induction N with
    | zero => rintro ⟨k, h1, h2, _⟩; omega
    | succ N ih =>
      intro hex
      by_cases hprev : ∃ k, 1 ≤ k ∧ k ≤ N ∧ iter k = b₀
      · exact ih hprev
      · obtain ⟨k, h1, h2, hk⟩ := hex
        have hkeq : k = N + 1 := by
          apply Classical.byContradiction; intro hne_k
          exact hprev ⟨k, h1, by omega, hk⟩
        subst hkeq
        exact ⟨N + 1, h1, hk, fun s hs1 hs2 hs_eq => hprev ⟨s, hs1, by omega, hs_eq⟩⟩
  obtain ⟨k0, hk0_1, hk0_eq⟩ := hrep
  obtain ⟨k, hk1, hk_eq, hk_min⟩ := hmin k0 ⟨k0, hk0_1, Nat.le_refl k0, hk0_eq⟩
  have hk2 : 2 ≤ k := by
    by_cases h1 : k = 1
    · subst h1; exact absurd (by simpa [hiterS, hiter0] using hk_eq) hne
    · omega
  let cyc : List (Fin m) := (List.range k).map iter
  have hlen : cyc.length = k := by simp [cyc]
  have hnod : cyc.Nodup := by
    have haux : ∀ s ≤ k, ((List.range s).map iter).Nodup := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        apply nodup_append_iff_k.mpr
        refine ⟨ih (by omega), List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
        intro x hx1 hx2
        simp only [List.mem_singleton] at hx2
        subst hx2
        obtain ⟨a, ha, ha_eq⟩ := List.mem_map.mp hx1
        have ha_lt : a < s := List.mem_range.mp ha
        have hcancel : ∀ r x y, iter (x + r) = iter (y + r) → iter x = iter y := by
          intro r
          induction r with
          | zero => intro x y h; simpa using h
          | succ r ihr =>
            intro x y h
            rw [Nat.add_succ, Nat.add_succ] at h
            exact ihr _ _ (hπ.1 _ _ h)
        have hback : iter (s - a) = b₀ := by
          symm
          exact hcancel a 0 (s - a) (by simpa [Nat.zero_add, show s - a + a = s by omega] using ha_eq)
        exact hk_min (s - a) (by omega) (by omega) hback
    exact haux k (Nat.le_refl k)
  refine ⟨cyc, hnod, by omega, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
  · intro t ht
    have htk : t < k := by rw [hlen] at ht; exact ht
    by_cases hlt : t + 1 < k
    · have hmod : (t + 1) % cyc.length = t + 1 := Nat.mod_eq_of_lt (by rw [hlen]; exact hlt)
      simp only [hmod]
      simp only [cyc, List.getElem_map, List.getElem_range]
      rfl
    · have hmod : (t + 1) % cyc.length = 0 := by
        rw [hlen, show t + 1 = k by omega, Nat.mod_self]
      simp only [hmod]
      simp only [cyc, List.getElem_map, List.getElem_range]
      change iter (t + 1) = iter 0
      rw [show t + 1 = k by omega]
      exact hk_eq

def diffCount {m : Nat} (σ₁ σ₂ : Fin m → Fin m) : Nat :=
  ((List.finRange m).filter (fun i => decide (σ₁ i ≠ σ₂ i))).length

theorem matchSignBit_eq_aux {V : List Cell} (hV : V.Nodup)
    (hm : (blackCells V).length = (whiteCells V).length) :
    ∀ (N : Nat) (σ₁ σ₂ : Fin (blackCells V).length → Fin (blackCells V).length),
      diffCount σ₁ σ₂ ≤ N →
      IsBij σ₁ → IsBij σ₂ →
      isValidBij V hm σ₁ = true → isValidBij V hm σ₂ = true →
      matchSignBit V hm σ₁ = matchSignBit V hm σ₂
  | 0, σ₁, σ₂, hle, _, _, _, _ => by
    have hEq : σ₁ = σ₂ := by
      funext i
      apply Classical.byContradiction
      intro hne
      have hmem : i ∈ (List.finRange (blackCells V).length).filter (fun j => decide (σ₁ j ≠ σ₂ j)) :=
        List.mem_filter.mpr ⟨mem_finRange_kc i, decide_eq_true hne⟩
      have hpos : 0 < diffCount σ₁ σ₂ := List.length_pos_of_mem hmem
      omega
    rw [hEq]
  | N + 1, σ₁, σ₂, hle, hbij1, hbij2, hval1, hval2 => by
    let m := (blackCells V).length
    by_cases h0 : diffCount σ₁ σ₂ = 0
    · exact matchSignBit_eq_aux hV hm 0 σ₁ σ₂ (by omega) hbij1 hbij2 hval1 hval2
    · -- Find `b₀` where `σ₁ b₀ ≠ σ₂ b₀`
      have hex_diff : ∃ b₀ : Fin m, σ₁ b₀ ≠ σ₂ b₀ := by
        cases hf : (List.finRange m).filter (fun j => decide (σ₁ j ≠ σ₂ j)) with
        | nil => unfold diffCount at h0; rw [hf] at h0; simp at h0
        | cons b₀ _ =>
          have hb := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self)
          exact ⟨b₀, of_decide_eq_true hb.2⟩
      obtain ⟨b₀, hb₀_ne⟩ := hex_diff
      -- Define `π = σ₂⁻¹ ∘ σ₁`
      let inv2 : Fin m → Fin m := fun w => Classical.choose (hbij2.2 w)
      have hinv2_spec : ∀ w, σ₂ (inv2 w) = w := fun w => Classical.choose_spec (hbij2.2 w)
      have hinv2_left : ∀ b, inv2 (σ₂ b) = b := fun b => hbij2.1 _ _ (hinv2_spec (σ₂ b))
      let π : Fin m → Fin m := fun b => inv2 (σ₁ b)
      have hπ_spec : ∀ b, σ₂ (π b) = σ₁ b := fun b => hinv2_spec (σ₁ b)
      have hπ_bij : IsBij π := by
        constructor
        · intro a b hab
          have := congrArg σ₂ hab
          rw [hπ_spec a, hπ_spec b] at this
          exact hbij1.1 a b this
        · intro y
          obtain ⟨x, hx⟩ := hbij1.2 (σ₂ y)
          exact ⟨x, hbij2.1 _ _ (by rw [hπ_spec x, hx])⟩
      have hπ_ne : π b₀ ≠ b₀ := by
        intro heq
        have := hπ_spec b₀
        rw [heq] at this
        exact hb₀_ne this.symm
      obtain ⟨cyc, hcyc_nod, hcyc_ge, hb₀_mem, hcyc_step⟩ := exists_orbit_cycle hπ_bij hπ_ne
      let k := cyc.length
      -- Flip `σ₁` along `cyc` using `shiftRight`: `σ₁' = shiftRight σ₁ cyc`
      let σ₁' := shiftRight σ₁ cyc
      have hσ₁'_bij : IsBij σ₁' := shiftRight_bij hbij1 cyc
      have hσ₁'_on_cyc : ∀ b ∈ cyc, σ₁' b = σ₂ b := by
        intro b hb
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hb
        let prev := (idx + k - 1) % k
        have hprev_lt : prev < k := Nat.mod_lt _ (by omega)
        have hprev_next : (prev + 1) % cyc.length = idx := by
          by_cases h0' : idx = 0
          · subst h0'
            have hp : prev = k - 1 := by simp only [prev, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [hp, show k - 1 + 1 = k by omega]; exact Nat.mod_self k
          · have hp : prev = idx - 1 := by
              simp only [prev]; rw [show idx + k - 1 = (idx - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hp, show idx - 1 + 1 = idx by omega]; exact Nat.mod_eq_of_lt hidx
        have hstep := hcyc_step prev hprev_lt
        have hsh := shiftRight_spec σ₁ hcyc_nod prev hprev_lt
        simp only [hprev_next] at hstep hsh
        change shiftRight σ₁ cyc cyc[idx] = σ₂ cyc[idx]
        rw [hsh, ← hπ_spec cyc[prev], hstep]
      have hσ₁'_off_cyc : ∀ b, b ∉ cyc → σ₁' b = σ₁ b :=
        fun b hb => shiftRight_not_mem σ₁ hb
      have hval1' : isValidBij V hm σ₁' = true := by
        unfold isValidBij
        apply List.all_eq_true.mpr
        intro i _
        by_cases hi : i ∈ cyc
        · have heq := hσ₁'_on_cyc i hi
          simp only [heq]
          exact List.all_eq_true.mp hval2 i (mem_finRange_kc i)
        · have heq := hσ₁'_off_cyc i hi
          simp only [heq]
          exact List.all_eq_true.mp hval1 i (mem_finRange_kc i)
      -- Show `diffCount σ₁' σ₂ < diffCount σ₁ σ₂`, hence `≤ N`.
      have hdiff_lt : diffCount σ₁' σ₂ < diffCount σ₁ σ₂ := by
        let L1 := (List.finRange m).filter (fun i => decide (σ₁ i ≠ σ₂ i))
        let L2 := (List.finRange m).filter (fun i => decide (σ₁' i ≠ σ₂ i))
        have hsub : ∀ x ∈ L2, x ∈ L1.erase b₀ := by
          intro x hx
          have hx' := List.mem_filter.mp hx
          have hne' : σ₁' x ≠ σ₂ x := of_decide_eq_true hx'.2
          have hx_not_cyc : x ∉ cyc := fun hm1 => hne' (hσ₁'_on_cyc x hm1)
          have hx_ne_b0 : x ≠ b₀ := fun heq => hx_not_cyc (heq ▸ hb₀_mem)
          have hne1 : σ₁ x ≠ σ₂ x := by rwa [hσ₁'_off_cyc x hx_not_cyc] at hne'
          exact (List.mem_erase_of_ne hx_ne_b0).mpr (List.mem_filter.mpr ⟨mem_finRange_kc x, decide_eq_true hne1⟩)
        have hb0_L1 : b₀ ∈ L1 := List.mem_filter.mpr ⟨mem_finRange_kc b₀, decide_eq_true hb₀_ne⟩
        have hsub_len : ∀ (a b : List (Fin m)), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
          intro a
          induction a with
          | nil => intro _ _ _; simp
          | cons u us ih =>
            intro b hna hs
            rcases List.nodup_cons.mp hna with ⟨hu_not, hus⟩
            have hu_in : u ∈ b := hs u (by simp)
            have hperm := List.perm_cons_erase hu_in
            have hle' := ih (b.erase u) hus (fun x hx =>
              (List.mem_erase_of_ne (fun h => hu_not (by rw [← h]; exact hx))).mpr (hs x (List.mem_cons_of_mem u hx)))
            have hlen := hperm.length_eq
            simp only [List.length_cons] at hlen ⊢
            omega
        have hL2_le := hsub_len L2 (L1.erase b₀) ((nodup_finRange_kc m).filter _) hsub
        have hperm1 := (List.perm_cons_erase hb0_L1).length_eq
        simp only [List.length_cons] at hperm1
        change L2.length < L1.length
        omega
      -- Build the alternating simple cycle `vs` of length `2 * k` and remaining matching `restM`.
      let vs : List Cell := cyc.flatMap (fun b =>
        [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)])
      have hvs_len : vs.length = 2 * k := by
        have haux : ∀ (l : List (Fin m)),
            (l.flatMap (fun b => [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)])).length =
            2 * l.length := by
          intro l
          induction l with
          | nil => simp
          | cons b bs ih => simp [List.flatMap_cons, ih]; omega
        exact haux cyc
      have hvs_get : ∀ i (hi : i < vs.length),
          vs[i] = if i % 2 = 0 then (blackCells V)[(cyc[i / 2]'(by omega)).val]
                  else (whiteCells V)[(σ₁ (cyc[i / 2]'(by omega))).val]'(by rw [← hm]; exact (σ₁ (cyc[i / 2]'(by omega))).isLt) := by
        have hlen_fn : ∀ (l : List (Fin m)),
            (l.flatMap (fun b => [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)])).length =
            2 * l.length := by
          intro l
          induction l with
          | nil => simp
          | cons b bs ih => simp [List.flatMap_cons, ih]; omega
        have haux : ∀ (l : List (Fin m)) (i : Nat) (hi : i < (l.flatMap (fun b =>
            [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)])).length),
            (l.flatMap (fun b =>
              [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)]))[i] =
            if i % 2 = 0 then (blackCells V)[(l[i / 2]'(by have := hlen_fn l; omega)).val]
            else (whiteCells V)[(σ₁ (l[i / 2]'(by have := hlen_fn l; omega))).val]'(Nat.lt_of_lt_of_eq (σ₁ (l[i / 2]'(by have := hlen_fn l; omega))).isLt hm) := by
          intro l
          induction l with
          | nil => intro i hi; simp at hi
          | cons b bs ih =>
            intro i hi
            simp only [List.flatMap_cons, List.cons_append, List.nil_append]
            match i with
            | 0 => simp
            | 1 => simp
            | i' + 2 =>
              simp only [List.getElem_cons_succ]
              have hhi' : i' < (bs.flatMap (fun b =>
                  [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)])).length := by
                simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at hi
                omega
              rw [ih i' hhi']
              have hmod : (i' + 2) % 2 = i' % 2 := by omega
              have hdiv : (i' + 2) / 2 = i' / 2 + 1 := by omega
              simp only [hmod, hdiv, List.getElem_cons_succ]
        exact haux cyc
      have hB_nod := blackCells_nodup hV
      have hW_nod := whiteCells_nodup hV
      have hvs_nod : vs.Nodup := by
        have haux : ∀ (l : List (Fin m)), l.Nodup →
            (l.flatMap (fun b => [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)])).Nodup := by
          intro l
          induction l with
          | nil => intro _; exact List.nodup_nil
          | cons b bs ih =>
            intro hn
            rcases List.nodup_cons.mp hn with ⟨hb_not, hbs⟩
            simp only [List.flatMap_cons, List.cons_append, List.nil_append]
            apply List.nodup_cons.mpr
            refine ⟨?_, List.nodup_cons.mpr ⟨?_, ih hbs⟩⟩
            · intro hmem
              rcases List.mem_cons.mp hmem with heq | htail
              · exact blackCells_disj_whiteCells V _ (List.getElem_mem _) (by rw [heq]; exact List.getElem_mem _)
              · obtain ⟨b', hb', hbb'⟩ := List.mem_flatMap.mp htail
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hbb'
                rcases hbb' with heq | heq
                · have : b = b' := Fin.ext (getElem_inj_of_nodup hB_nod b.isLt b'.isLt heq)
                  exact hb_not (this ▸ hb')
                · exact blackCells_disj_whiteCells V _ (List.getElem_mem _) (by rw [heq]; exact List.getElem_mem _)
            · intro htail
              obtain ⟨b', hb', hbb'⟩ := List.mem_flatMap.mp htail
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hbb'
              rcases hbb' with heq | heq
              · exact blackCells_disj_whiteCells V (blackCells V)[b'.val] (List.getElem_mem _) (by rw [← heq]; exact List.getElem_mem _)
              · have hσ_eq : σ₁ b = σ₁ b' :=
                  Fin.ext (getElem_inj_of_nodup hW_nod (hm ▸ (σ₁ b).isLt) (hm ▸ (σ₁ b').isLt) heq)
                have : b = b' := hbij1.1 b b' hσ_eq
                exact hb_not (this ▸ hb')
        exact haux cyc hcyc_nod
      have hvs_cyc : SimpleCycle vs := by
        refine ⟨hvs_nod, by omega, ?_⟩
        intro i
        rw [hvs_get i.val i.isLt, hvs_get ((i.val + 1) % vs.length) (Nat.mod_lt _ (by omega))]
        by_cases hev : i.val % 2 = 0
        · have hmod : (i.val + 1) % vs.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hodd : ¬ ((i.val + 1) % 2 = 0) := by omega
          have hdiv : (i.val + 1) / 2 = i.val / 2 := by omega
          simp only [hmod, hev, ↓reduceIte, hodd, hdiv]
          exact List.all_eq_true.mp hval1 cyc[i.val / 2] (mem_finRange_kc _)
        · have hmod_ev : ((i.val + 1) % vs.length) % 2 = 0 := by
            by_cases hlt : i.val + 1 < vs.length
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · rw [show i.val + 1 = vs.length by omega, Nat.mod_self]
          simp only [hev, ↓reduceIte, hmod_ev]
          have hdiv_next : ((i.val + 1) % vs.length) / 2 = (i.val / 2 + 1) % k := by
            by_cases hlt : i.val + 1 < vs.length
            · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [show i.val + 1 = vs.length by omega, Nat.mod_self,
                  show i.val / 2 + 1 = k by omega, Nat.mod_self]
          simp only [hdiv_next]
          have hstep : π cyc[i.val / 2] = cyc[(i.val / 2 + 1) % k]'(Nat.mod_lt _ (by omega)) :=
            hcyc_step (i.val / 2) (by omega)
          simp only [← hstep]
          have hadj2 := List.all_eq_true.mp hval2 (π cyc[i.val / 2]) (mem_finRange_kc _)
          simp only [hπ_spec] at hadj2
          rw [adjacent_comm]; exact hadj2
      -- Build remaining matching `restM` covering `V \ vs`.
      let offIdx : List (Fin m) := (List.finRange m).filter (fun i => decide (i ∉ cyc))
      let restM : Tiling := offIdx.map (fun b =>
        ((blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)))
      have hrest_valid : ∀ d ∈ restM, adjacent d.1 d.2 = true := by
        intro d hd
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hd
        exact List.all_eq_true.mp hval1 b (mem_finRange_kc b)
      have hcovers : (vs ++ tilingCells restM).Perm V := by
        have hidx_perm : (cyc ++ offIdx).Perm (List.finRange m) := by
          apply perm_of_nodup_mem_iff_kc
          · apply nodup_append_iff_k.mpr
            refine ⟨hcyc_nod, (nodup_finRange_kc m).filter _, ?_⟩
            intro x hx1 hx2
            exact of_decide_eq_true (List.mem_filter.mp hx2).2 hx1
          · exact nodup_finRange_kc m
          · intro x
            simp only [List.mem_append, mem_finRange_kc, iff_true, offIdx, List.mem_filter,
              decide_eq_true_eq, true_and]
            exact Classical.em (x ∈ cyc)
        have htc_rest : tilingCells restM = offIdx.flatMap (fun b =>
            [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)]) := by
          unfold tilingCells restM
          rw [List.flatMap_map]; rfl
        rw [htc_rest]
        have hflat : vs ++ offIdx.flatMap (fun b =>
            [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)]) =
            (cyc ++ offIdx).flatMap (fun b =>
              [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)]) := by
          simp [vs, List.flatMap_append]
        rw [hflat]
        have hperm_flat : ((cyc ++ offIdx).flatMap (fun b =>
            [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)])).Perm
            ((List.finRange m).flatMap (fun b =>
              [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)])) :=
          perm_flatMap_kc hidx_perm _
        -- Flatten `(finRange m).flatMap [B[b], W[σ₁ b]]` into `B ++ W` perm `V`
        have hgen : ∀ (l : List (Fin m)),
            (l.flatMap (fun b => [(blackCells V)[b.val], (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt)])).Perm
            (l.map (fun b => (blackCells V)[b.val]) ++
             l.map (fun b => (whiteCells V)[(σ₁ b).val]'(hm ▸ (σ₁ b).isLt))) := by
          intro l
          induction l with
          | nil => exact List.Perm.refl _
          | cons b bs ih =>
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons]
            exact (List.Perm.cons _ (List.Perm.cons _ ih)).trans (List.Perm.cons _ List.perm_middle.symm)
        have hB_eq : (List.finRange m).map (fun i => (blackCells V)[i.val]) = blackCells V := by
          apply List.ext_getElem
          · simp [m]
          · intro i h1 h2; simp [Fin.cast]
        have hW_perm : ((List.finRange m).map (fun i => (whiteCells V)[(σ₁ i).val]'(hm ▸ (σ₁ i).isLt))).Perm (whiteCells V) := by
          have hmap : (List.finRange m).map (fun i => (whiteCells V)[(σ₁ i).val]'(hm ▸ (σ₁ i).isLt)) =
              ((List.finRange m).map σ₁).map (fun j => (whiteCells V)[j.val]'(hm ▸ j.isLt)) := by
            rw [List.map_map]; rfl
          rw [hmap]
          have hp := (perm_map_bij hbij1).map (fun j : Fin m => (whiteCells V)[j.val]'(hm ▸ j.isLt))
          have heq : (List.finRange m).map (fun j : Fin m => (whiteCells V)[j.val]'(hm ▸ j.isLt)) = whiteCells V := by
            apply List.ext_getElem
            · simp [m, hm]
            · intro i h1 h2; simp [Fin.cast]
          rwa [heq] at hp
        have hstep2 := hgen (List.finRange m)
        rw [hB_eq] at hstep2
        exact hperm_flat.trans (hstep2.trans ((hW_perm.append_left (blackCells V)).trans (perm_black_append_white V).symm))
      -- Apply `kasteleyn_cycle_parity`!
      have hkast := kasteleyn_cycle_parity hV hvs_cyc hrest_valid hcovers
      have hhalf : vs.length / 2 = k := by omega
      rw [hhalf] at hkast
      -- Connect `cycleEdges vs` to the `σ₁`-edges and `σ₁'`-edges on `cyc`!
      have hedge_diff : xor (matchEdgeBit V hm σ₁) (matchEdgeBit V hm σ₁') =
          xorList ((cycleEdges vs).map (kasteleynBit V)) := by
        unfold matchEdgeBit
        rw [← xorList_map_xor]
        -- Split `finRange m` into `cyc ++ offIdx`; on `offIdx`, `σ₁' b = σ₁ b`, so XOR is `false`!
        have hidx_perm : (List.finRange m).Perm (cyc ++ offIdx) := by
          apply perm_of_nodup_mem_iff_kc (nodup_finRange_kc m)
          · apply nodup_append_iff_k.mpr
            refine ⟨hcyc_nod, (nodup_finRange_kc m).filter _, ?_⟩
            intro x hx1 hx2; exact of_decide_eq_true (List.mem_filter.mp hx2).2 hx1
          · intro x
            simp only [List.mem_append, mem_finRange_kc, true_iff, offIdx, List.mem_filter,
              decide_eq_true_eq, true_and]
            exact Classical.em (x ∈ cyc)
        rw [xorList_perm (hidx_perm.map _), List.map_append, xorList_append]
        have hoff_z : xorList (offIdx.map (fun i =>
            xor (kasteleynBit V (edgeOfCells (blackCells V)[i.val] ((whiteCells V)[(σ₁ i).val]'(hm ▸ (σ₁ i).isLt))))
                (kasteleynBit V (edgeOfCells (blackCells V)[i.val] ((whiteCells V)[(σ₁' i).val]'(hm ▸ (σ₁' i).isLt)))))) = false := by
          have h0' : ∀ i ∈ offIdx,
              xor (kasteleynBit V (edgeOfCells (blackCells V)[i.val] ((whiteCells V)[(σ₁ i).val]'(hm ▸ (σ₁ i).isLt))))
                  (kasteleynBit V (edgeOfCells (blackCells V)[i.val] ((whiteCells V)[(σ₁' i).val]'(hm ▸ (σ₁' i).isLt)))) = false := by
            intro i hi
            have hnot : i ∉ cyc := of_decide_eq_true (List.mem_filter.mp hi).2
            rw [hσ₁'_off_cyc i hnot, xor_self']
          rw [xorList_map_congr h0', xorList_map_const_false]
        rw [hoff_z, xor_false']
        -- Now show `xorList (cyc.map (bit_σ₁ ^^ bit_σ₁')) = xorList ((cycleEdges vs).map kasteleynBit)`.
        -- Index `cycleEdges vs` by `t : Fin k` (pair `2*t` and `2*t + 1`)!
        have hce_eq : xorList ((cycleEdges vs).map (kasteleynBit V)) =
            xorList ((List.finRange k).map (fun t : Fin k =>
              xor (kasteleynBit V (edgeOfCells (blackCells V)[cyc[t.val].val] ((whiteCells V)[(σ₁ cyc[t.val]).val]'(by rw [← hm]; exact (σ₁ cyc[t.val]).isLt))))
                  (kasteleynBit V (edgeOfCells (blackCells V)[(cyc[(t.val + 1) % k]'(Nat.mod_lt _ (by omega))).val]
                    ((whiteCells V)[(σ₁ cyc[t.val]).val]'(by rw [← hm]; exact (σ₁ cyc[t.val]).isLt)))))) := by
          unfold cycleEdges
          rw [List.map_map]
          have hpair_xor : ∀ (n : Nat) (f : Fin (2 * n) → Bool),
              xorList ((List.finRange (2 * n)).map f) =
                xorList ((List.finRange n).map (fun t : Fin n =>
                  xor (f ⟨2 * t.val, by omega⟩) (f ⟨2 * t.val + 1, by omega⟩))) := by
            intro n
            induction n with
            | zero => intro _; rfl
            | succ n ih =>
              intro f
              have hfr : ∀ (a : Nat) (g : Fin (a + 2) → Bool),
                  xorList ((List.finRange (a + 2)).map g) =
                    xor (xor (g ⟨0, by omega⟩) (g ⟨1, by omega⟩))
                        (xorList ((List.finRange a).map (fun x => g ⟨x.val + 2, by omega⟩))) := by
                intro a g
                rw [xorList_finRange_succ, xorList_finRange_succ]
                have h0 : (0 : Fin (a + 2)) = ⟨0, by omega⟩ := rfl
                have h1 : (0 : Fin (a + 1)).succ = ⟨1, by omega⟩ := Fin.ext (by simp)
                have h2 : (fun x : Fin a => g x.succ.succ) = (fun x : Fin a => g ⟨x.val + 2, by omega⟩) := by
                  funext x; rfl
                rw [h0, h1, h2]
                generalize g ⟨0, by omega⟩ = u
                generalize g ⟨1, by omega⟩ = v
                generalize xorList ((List.finRange a).map (fun x => g ⟨x.val + 2, by omega⟩)) = w
                cases u <;> cases v <;> cases w <;> rfl
              have hcast : ∀ (a b : Nat) (hab : a = b) (g : Fin a → Bool),
                  xorList ((List.finRange a).map g) = xorList ((List.finRange b).map (fun i => g ⟨i.val, hab ▸ i.isLt⟩)) := by
                intro a b hab g; subst hab; rfl
              rw [hcast (2 * (n + 1)) (2 * n + 2) (by omega) f, hfr (2 * n),
                  ih (fun x => f ⟨x.val + 2, by omega⟩), xorList_finRange_succ]
              congr 1
          have hcast_vs : ∀ (a b : Nat) (hab : a = b) (g : Fin a → Bool),
              xorList ((List.finRange a).map g) = xorList ((List.finRange b).map (fun i => g ⟨i.val, hab ▸ i.isLt⟩)) := by
            intro a b hab g; subst hab; rfl
          rw [hcast_vs vs.length (2 * k) hvs_len, hpair_xor k]
          apply xorList_map_congr
          intro t _
          dsimp only [Function.comp_apply]
          congr 1
          · -- Even edge `2*t -> 2*t + 1`
            rw [hvs_get (2 * t.val) (by omega),
                hvs_get ((2 * t.val + 1) % vs.length) (Nat.mod_lt _ (by omega))]
            have hmod : (2 * t.val + 1) % vs.length = 2 * t.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hev0 : (2 * t.val) % 2 = 0 := by omega
            have hodd1 : ¬ ((2 * t.val + 1) % 2 = 0) := by omega
            have hd0 : (2 * t.val) / 2 = t.val := by omega
            have hd1 : (2 * t.val + 1) / 2 = t.val := by omega
            simp only [hmod, hev0, hodd1, hd0, hd1, ↓reduceIte]
          · -- Odd edge `2*t + 1 -> (2*t + 2) % (2*k)`
            rw [hvs_get (2 * t.val + 1) (by omega),
                hvs_get ((2 * t.val + 1 + 1) % vs.length) (Nat.mod_lt _ (by omega))]
            have hodd1 : ¬ ((2 * t.val + 1) % 2 = 0) := by omega
            have hmod_ev : ((2 * t.val + 1 + 1) % vs.length) % 2 = 0 := by
              by_cases hlt : 2 * t.val + 2 < vs.length
              · rw [show 2 * t.val + 1 + 1 = 2 * t.val + 2 by omega, Nat.mod_eq_of_lt hlt]; omega
              · rw [show 2 * t.val + 1 + 1 = vs.length by omega, Nat.mod_self]
            have hd1 : (2 * t.val + 1) / 2 = t.val := by omega
            have hd2 : ((2 * t.val + 1 + 1) % vs.length) / 2 = (t.val + 1) % k := by
              by_cases hlt : 2 * t.val + 2 < vs.length
              · rw [show 2 * t.val + 1 + 1 = 2 * t.val + 2 by omega, Nat.mod_eq_of_lt hlt,
                    Nat.mod_eq_of_lt (by omega)]; omega
              · rw [show 2 * t.val + 1 + 1 = vs.length by omega, Nat.mod_self,
                    show t.val + 1 = k by omega, Nat.mod_self]
            simp only [hodd1, hmod_ev, hd1, hd2, ↓reduceIte]
            have hadj_odd : adjacent ((whiteCells V)[(σ₁ cyc[t.val]).val]'(by rw [← hm]; exact (σ₁ cyc[t.val]).isLt))
                (blackCells V)[(cyc[(t.val + 1) % k]'(Nat.mod_lt _ (by omega))).val] = true := by
              rw [adjacent_comm]
              have hstep := hcyc_step t.val t.isLt
              rw [← hstep]
              have h2 := List.all_eq_true.mp hval2 (π cyc[t.val]) (mem_finRange_kc _)
              simp only [hπ_spec] at h2
              exact h2
            rw [edgeOfCells_comm hadj_odd]
        rw [hce_eq, xorList_map_xor, xorList_map_xor]
        congr 1
        · -- `cyc.map f1 = (finRange k).map (fun t => f1 cyc[t])`
          have heq : cyc = (List.finRange k).map (fun t : Fin k => cyc[t.val]) := by
            apply List.ext_getElem
            · simp [k]
            · intro i h1 h2; simp [Fin.cast]
          conv => lhs; rw [heq]
          rw [List.map_map]; rfl
        · -- `cyc.map f2` has same XOR as `(finRange k).map (fun t => f2 cyc[(t+1)%k])`
          have hcyc_shift_perm : cyc.Perm ((List.finRange k).map (fun t : Fin k => cyc[(t.val + 1) % k]'(Nat.mod_lt _ (by omega)))) := by
            apply perm_of_nodup_mem_iff_kc hcyc_nod
            · apply nodup_map_of_injective _ (nodup_finRange_kc k)
              intro a b h
              have h1 := getElem_inj_of_nodup hcyc_nod (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
              apply Fin.ext
              by_cases ha : a.val + 1 < k <;> by_cases hb : b.val + 1 < k
              · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
              · rw [Nat.mod_eq_of_lt ha, show b.val + 1 = k by omega, Nat.mod_self] at h1; omega
              · rw [Nat.mod_eq_of_lt hb, show a.val + 1 = k by omega, Nat.mod_self] at h1; omega
              · omega
            · intro x
              constructor
              · intro hx
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
                let p := (idx + k - 1) % k
                refine List.mem_map.mpr ⟨⟨p, Nat.mod_lt _ (by omega)⟩, mem_finRange_kc _, ?_⟩
                have hp_next : (p + 1) % k = idx := by
                  by_cases h0' : idx = 0
                  · subst h0'; simp [p, Nat.mod_eq_of_lt (by omega : k - 1 < k)]; rw [show k - 1 + 1 = k by omega, Nat.mod_self]
                  · have : p = idx - 1 := by
                      simp only [p]; rw [show idx + k - 1 = (idx - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    rw [this, show idx - 1 + 1 = idx by omega, Nat.mod_eq_of_lt hidx]
                simp only [hp_next]
              · intro hx
                obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
                exact List.getElem_mem _
          rw [xorList_perm (hcyc_shift_perm.map _), List.map_map]
          apply xorList_map_congr; intro t _
          dsimp only [Function.comp_apply]
          have hsh : shiftRight σ₁ cyc (cyc[(t.val + 1) % k]'(Nat.mod_lt _ (by omega))) = σ₁ cyc[t.val] :=
            shiftRight_spec σ₁ hcyc_nod t.val t.isLt
          simp only [σ₁', hsh]
      -- Combine `invBit` flip + `matchEdgeBit` flip!
      have hinv_flip := invBit_shiftRight hbij1 hcyc_nod (by intro h; rw [h] at hcyc_ge; simp at hcyc_ge)
      have hsame_sign : matchSignBit V hm σ₁ = matchSignBit V hm σ₁' := by
        unfold matchSignBit
        rw [hinv_flip]
        rw [hkast] at hedge_diff
        generalize invBit σ₁ = a
        generalize matchEdgeBit V hm σ₁ = b at hedge_diff ⊢
        generalize matchEdgeBit V hm σ₁' = c at hedge_diff ⊢
        generalize decide ((k - 1) % 2 = 1) = p at hedge_diff ⊢
        cases a <;> cases b <;> cases c <;> cases p <;> simp_all
      rw [hsame_sign]
      exact matchSignBit_eq_aux hV hm N σ₁' σ₂ (by omega) hσ₁'_bij hbij2 hval1' hval2

theorem matchSignBit_eq {V : List Cell} (hV : V.Nodup)
    (hm : (blackCells V).length = (whiteCells V).length)
    {σ₁ σ₂ : Fin (blackCells V).length → Fin (blackCells V).length}
    (hbij1 : IsBij σ₁) (hbij2 : IsBij σ₂)
    (hval1 : isValidBij V hm σ₁ = true) (hval2 : isValidBij V hm σ₂ = true) :
    matchSignBit V hm σ₁ = matchSignBit V hm σ₂ :=
  matchSignBit_eq_aux hV hm (diffCount σ₁ σ₂) σ₁ σ₂ (Nat.le_refl _) hbij1 hbij2 hval1 hval2

/-! ## Section 8: Main Kasteleyn Theorem (`|det K| = T(V)` in squared `Q` form) -/

/-- Bipartite Kasteleyn theorem: for any canonically sorted board `V` with equal numbers
    of black and white cells, `(det (kasteleynMat V hm))^2 = (TilingCount V : Q)^2`. -/
theorem kasteleyn_det_sq {V : List Cell}
    (hs : V.Pairwise (fun a b => cellLt a b = true))
    (hm : (blackCells V).length = (whiteCells V).length) :
    (Matrix.det (kasteleynMat V hm)) ^ 2 = ((TilingCount V : Q)) ^ 2 := by
  have hV : V.Nodup := hs.imp (fun h => cellLt_ne h)
  rw [det_eq_sumList_allBijs (kasteleynMat V hm)]
  rw [sumList_filter_zero (allBijs (blackCells V).length) (isValidBij V hm) _
      (fun σ _ hinv => invalidBij_term_zero V hm hinv)]
  let valid := (allBijs (blackCells V).length).filter (isValidBij V hm)
  have hlen : valid.length = TilingCount V := validBijs_length_eq_tilingCount hs hm
  change (sumList (valid.map (fun σ => bitSign (invBit σ) * Matrix.prod (fun i => kasteleynMat V hm i (σ i))))) ^ 2 =
    ((TilingCount V : Q)) ^ 2
  cases hv : valid with
  | nil =>
    rw [hv] at hlen
    simp only [List.length_nil] at hlen
    rw [← hlen]
    simp only [List.map_nil, sumList_nil]
    have h0 : ((0 : Nat) : Q) = 0 := rfl
    rw [h0]
  | cons σ₀ rest =>
    have hσ₀_mem : σ₀ ∈ valid := by rw [hv]; exact List.mem_cons_self
    have hσ₀_bij : IsBij σ₀ := allBijs_bij (List.mem_filter.mp hσ₀_mem).1
    have hσ₀_val : isValidBij V hm σ₀ = true := (List.mem_filter.mp hσ₀_mem).2
    have hconst : ∀ σ ∈ valid,
        bitSign (invBit σ) * Matrix.prod (fun i => kasteleynMat V hm i (σ i)) =
          bitSign (matchSignBit V hm σ₀) := by
      intro σ hσ
      have hbij := allBijs_bij (List.mem_filter.mp hσ).1
      have hval := (List.mem_filter.mp hσ).2
      rw [validBij_term_eq V hm hval, matchSignBit_eq hV hm hbij hσ₀_bij hval hσ₀_val]
    have hsum : sumList ((σ₀ :: rest).map (fun σ =>
          bitSign (invBit σ) * Matrix.prod (fun i => kasteleynMat V hm i (σ i)))) =
        ((σ₀ :: rest).length : Q) * bitSign (matchSignBit V hm σ₀) := by
      rw [sumList_map_congr (fun σ hσ => hconst σ (by rw [hv]; exact hσ)), sumList_map_const]
    rw [hsum, ← hlen, hv]
    have hsq := bitSign_sq (matchSignBit V hm σ₀)
    have hpow2 : ∀ x : Q, x ^ 2 = x * x := fun x => by domino_ring
    rw [hpow2, hpow2]
    generalize ((σ₀ :: rest).length : Q) = t
    generalize bitSign (matchSignBit V hm σ₀) = s at hsq ⊢
    calc (t * s) * (t * s) = (t * t) * (s * s) := by domino_ring
      _ = (t * t) * 1 := by rw [hsq]
      _ = t * t := by domino_ring

/-- Corollary: if `TilingCount V > 0`, then `det (kasteleynMat V hm) ≠ 0`. -/
theorem kasteleyn_det_ne_zero {V : List Cell}
    (hs : V.Pairwise (fun a b => cellLt a b = true))
    (hm : (blackCells V).length = (whiteCells V).length)
    (ht : 0 < TilingCount V) :
    Matrix.det (kasteleynMat V hm) ≠ 0 := by
  intro hz
  have hsq := kasteleyn_det_sq hs hm
  rw [hz] at hsq
  have h0 : (0 : Q) ^ 2 = 0 := by domino_ring
  rw [h0] at hsq
  have hpos : (0 : Q) < ((TilingCount V : Q)) ^ 2 := Q.pow_pos (Q.natCast_pos ht) 2
  exact (Q.ne_zero_of_pos hpos) hsq.symm

end Domino32
