import Domino32.Basic
import Domino32.Matching

namespace Domino32

/-! # Purely Finite Combinatorial Grid-Cycle Parity (A1, A2, A3)

Main results:
- A1 (`kasteleyn_fubini`): `xorList (E.map (kasteleynBit V)) = xorList (V.map (chi E))`
- A2 (`chi_eq_of_adjacent_not_incident`): adjacent cells outside `B(E)` have equal `chi E`
- A3 (`simpleCycle_boundary_chi`): for any simple grid cycle `vs` of length `2k`,
  `xorList (vs.map (chi (cycleEdges vs))) = decide ((vs.length / 2 - 1) % 2 = 1)`.
-/

/-! ## Basic list helpers (zero Mathlib) -/

private theorem mem_finRange_kc : ∀ {n : Nat} (i : Fin n), i ∈ List.finRange n
  | 0, i => Fin.elim0 i
  | _ + 1, i => by
    rw [List.finRange_succ]
    refine Fin.cases ?_ ?_ i
    · exact List.mem_cons_self
    · intro k; exact List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨k, mem_finRange_kc k, rfl⟩)

private theorem nodup_finRange_kc : ∀ (n : Nat), (List.finRange n).Nodup
  | 0 => by simp [List.finRange]
  | n + 1 => by
    rw [List.finRange_succ]
    apply List.nodup_cons.mpr
    refine ⟨?_, ?_⟩
    · intro hm; obtain ⟨k, _, hk⟩ := List.mem_map.mp hm; exact Fin.succ_ne_zero k hk
    · exact List.pairwise_map.mpr <| (nodup_finRange_kc n).imp (fun hne heq => hne (Fin.succ_inj.mp heq))

private theorem getElem_inj_of_nodup {α : Type} : ∀ {l : List α}, l.Nodup →
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: t, hn, i, j, hi, hj, heq => by
    rcases List.nodup_cons.mp hn with ⟨ha, ht⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp at heq
        exact absurd (heq ▸ List.getElem_mem (by simpa using hj)) ha
    | succ i' =>
      cases j with
      | zero =>
        simp at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simpa using hi)) ha
      | succ j' =>
        simp at heq
        exact congrArg Nat.succ (getElem_inj_of_nodup ht (by simpa using hi) (by simpa using hj) heq)

private theorem nodup_append_iff_kc {α : Type} {l₁ l₂ : List α} :
    (l₁ ++ l₂).Nodup ↔ l₁.Nodup ∧ l₂.Nodup ∧ ∀ x ∈ l₁, x ∉ l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or]
    rw [ih]
    constructor
    · rintro ⟨⟨h1, h2⟩, ht1, ht2, hdisj⟩
      refine ⟨⟨h1, ht1⟩, ht2, ?_⟩
      rintro x (rfl | hx)
      · exact h2
      · exact hdisj x hx
    · rintro ⟨⟨h1, ht1⟩, ht2, hdisj⟩
      refine ⟨⟨h1, hdisj a (Or.inl rfl)⟩, ht1, ht2, fun x hx => hdisj x (Or.inr hx)⟩

private theorem perm_of_nodup_mem_iff_kc {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.refl _
    | cons a _ => exact absurd ((hiff a).mpr (by simp)) (by simp)
  | cons a t₁ ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha_not, ht₁⟩
    have ha₂ : a ∈ l₂ := (hiff a).mp (by simp)
    have hp₂ := List.perm_cons_erase ha₂
    have ht₂ := h2.erase a
    have ha_not₂ : a ∉ l₂.erase a := List.Nodup.not_mem_erase h2
    have hiff' : ∀ x, x ∈ t₁ ↔ x ∈ l₂.erase a := by
      intro x
      by_cases hxa : x = a
      · subst x; simp [ha_not, ha_not₂]
      · rw [List.mem_erase_of_ne hxa, ← hiff x]; simp [hxa]
    exact (List.Perm.cons a (ih ht₁ ht₂ hiff')).trans hp₂.symm

def listRotate {α : Type} (l : List α) (k : Nat) : List α :=
  l.drop (k % l.length) ++ l.take (k % l.length)

theorem listRotate_length {α : Type} (l : List α) (k : Nat) : (listRotate l k).length = l.length := by
  unfold listRotate
  rw [List.length_append, List.length_drop, List.length_take]
  cases l with
  | nil => simp
  | cons a t =>
    have hlt : k % (a :: t).length < (a :: t).length := Nat.mod_lt _ (by simp)
    omega

theorem listRotate_perm {α : Type} (l : List α) (k : Nat) : (listRotate l k).Perm l := by
  unfold listRotate
  exact List.perm_append_comm.trans (by rw [List.take_append_drop])

theorem listRotate_nodup {α : Type} {l : List α} (h : l.Nodup) (k : Nat) : (listRotate l k).Nodup :=
  (listRotate_perm l k).nodup_iff.mpr h

theorem listRotate_getElem {α : Type} {l : List α} (k : Nat) {i : Nat}
    (hi : i < (listRotate l k).length) :
    (listRotate l k)[i] = l[(i + k) % l.length]'(Nat.mod_lt _ (by rw [listRotate_length] at hi; omega)) := by
  have hlen : (listRotate l k).length = l.length := listRotate_length l k
  have hn : 0 < l.length := by omega
  have hr : k % l.length < l.length := Nat.mod_lt _ hn
  have hdrop_len : (l.drop (k % l.length)).length = l.length - k % l.length := List.length_drop
  simp only [listRotate]
  by_cases hlt : i < l.length - k % l.length
  · rw [List.getElem_append_left (by omega), List.getElem_drop]
    have hidx : k % l.length + i = (i + k) % l.length := by
      have hk : k = l.length * (k / l.length) + k % l.length := (Nat.div_add_mod k l.length).symm
      calc k % l.length + i = (k % l.length + i) % l.length := (Nat.mod_eq_of_lt (by omega)).symm
        _ = (i + k % l.length + l.length * (k / l.length)) % l.length := by
            rw [Nat.add_mul_mod_self_left]; congr 1; omega
        _ = (i + k) % l.length := by congr 1; omega
    congr 1
  · rw [List.getElem_append_right (by omega), List.getElem_take]
    have hidx : i - (l.drop (k % l.length)).length = (i + k) % l.length := by
      rw [hdrop_len]
      have hk : k = l.length * (k / l.length) + k % l.length := (Nat.div_add_mod k l.length).symm
      have hmul : l.length * (1 + k / l.length) = l.length + l.length * (k / l.length) := by
        rw [Nat.mul_add, Nat.mul_one]
      calc i - (l.length - k % l.length)
          = (i - (l.length - k % l.length)) % l.length := (Nat.mod_eq_of_lt (by omega)).symm
        _ = ((i - (l.length - k % l.length)) + l.length * (1 + k / l.length)) % l.length := by
            rw [Nat.add_mul_mod_self_left]
        _ = (i + k) % l.length := by congr 1; omega
    congr 1

/-! ## Grid edges -/

inductive GridEdge where
  | horiz (r c : Int) : GridEdge
  | vert (r c : Int) : GridEdge
  deriving DecidableEq, Repr

def edgeOfCells (p q : Cell) : GridEdge :=
  if p.1 == q.1 then
    GridEdge.horiz p.1 (if p.2 ≤ q.2 then p.2 else q.2)
  else
    GridEdge.vert (if p.1 ≤ q.1 then p.1 else q.1) p.2

theorem edgeOfCells_comm {p q : Cell} (h : adjacent p q = true) :
    edgeOfCells p q = edgeOfCells q p := by
  rcases p with ⟨pr, pc⟩; rcases q with ⟨qr, qc⟩
  simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  unfold edgeOfCells
  rcases h with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
  · simp [hr]; split <;> split <;> omega
  · simp [hr]; split <;> split <;> omega
  · have hne1 : ¬ (pr == qr) := by simp; omega
    have hne2 : ¬ (qr == pr) := by simp; omega
    simp [hne1, hne2, hc]; split <;> split <;> omega
  · have hne1 : ¬ (pr == qr) := by simp; omega
    have hne2 : ¬ (qr == pr) := by simp; omega
    simp [hne1, hne2, hc]; split <;> split <;> omega

def GridEdge.incident (p : Cell) : GridEdge → Bool
  | .horiz r c => (p == (r, c)) || (p == (r, c + 1))
  | .vert r c => (p == (r, c)) || (p == (r + 1, c))

theorem edgeOfCells_incident_iff {p q x : Cell} (h : adjacent p q = true) :
    (edgeOfCells p q).incident x = true ↔ x = p ∨ x = q := by
  rcases p with ⟨pr, pc⟩; rcases q with ⟨qr, qc⟩; rcases x with ⟨xr, xc⟩
  simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  unfold edgeOfCells
  rcases h with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
  · have h1 : ¬ (pc ≤ qc) := by omega
    simp [hr, h1, GridEdge.incident]; omega
  · have h1 : pc ≤ qc := by omega
    simp [hr, h1, GridEdge.incident]; omega
  · have hne : (pr == qr) = false := by simp; omega
    have h1 : ¬ (pr ≤ qr) := by omega
    simp [hne, h1, GridEdge.incident]; omega
  · have hne : (pr == qr) = false := by simp; omega
    have h1 : pr ≤ qr := by omega
    simp [hne, h1, GridEdge.incident]; omega

theorem edgeOfCells_incident_left {p q : Cell} (h : adjacent p q = true) :
    (edgeOfCells p q).incident p = true :=
  (edgeOfCells_incident_iff h).mpr (Or.inl rfl)

theorem edgeOfCells_incident_right {p q : Cell} (h : adjacent p q = true) :
    (edgeOfCells p q).incident q = true :=
  (edgeOfCells_incident_iff h).mpr (Or.inr rfl)

theorem edgeOfCells_eq_iff {p₁ q₁ p₂ q₂ : Cell} (h1 : adjacent p₁ q₁ = true) (h2 : adjacent p₂ q₂ = true) :
    edgeOfCells p₁ q₁ = edgeOfCells p₂ q₂ ↔ (p₁ = p₂ ∧ q₁ = q₂) ∨ (p₁ = q₂ ∧ q₁ = p₂) := by
  constructor
  · intro heq
    have hp1 : (edgeOfCells p₂ q₂).incident p₁ = true := heq ▸ edgeOfCells_incident_left h1
    have hq1 : (edgeOfCells p₂ q₂).incident q₁ = true := heq ▸ edgeOfCells_incident_right h1
    have hp1' := (edgeOfCells_incident_iff h2).mp hp1
    have hq1' := (edgeOfCells_incident_iff h2).mp hq1
    have hne1 := adjacent_ne h1
    rcases hp1' with rfl | rfl <;> rcases hq1' with rfl | rfl
    · exact absurd rfl hne1
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact edgeOfCells_comm h1

/-! ## XOR list algebra -/

def xorList (l : List Bool) : Bool := l.foldr xor false

@[simp] theorem xorList_nil : xorList [] = false := rfl
@[simp] theorem xorList_cons (b : Bool) (l : List Bool) : xorList (b :: l) = xor b (xorList l) := rfl

theorem xor_comm' (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
theorem xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem xor_self' (a : Bool) : xor a a = false := by cases a <;> rfl
theorem xor_false' (a : Bool) : xor a false = a := by cases a <;> rfl
theorem false_xor' (a : Bool) : xor false a = a := by cases a <;> rfl

theorem xorList_append (l₁ l₂ : List Bool) :
    xorList (l₁ ++ l₂) = xor (xorList l₁) (xorList l₂) := by
  induction l₁ with
  | nil => simp [xorList]
  | cons a t ih =>
    simp only [List.cons_append, xorList_cons, ih, xor_assoc']

theorem xorList_perm {l₁ l₂ : List Bool} (hp : l₁.Perm l₂) : xorList l₁ = xorList l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [xorList_cons, ih]
  | swap x y l =>
    simp only [xorList_cons]
    cases x <;> cases y <;> cases xorList l <;> rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem xorList_map_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorList (l.map (fun x => xor (f x) (g x))) = xor (xorList (l.map f)) (xorList (l.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, xorList_cons, ih]
    cases f a <;> cases g a <;> cases xorList (t.map f) <;> cases xorList (t.map g) <;> rfl

theorem xorList_map_const_false {α : Type} (l : List α) :
    xorList (l.map (fun _ => false)) = false := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [xorList_cons, ih]

theorem xorList_map_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    xorList (l.map f) = xorList (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, xorList_cons, h a (by simp)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem xorList_map_ite_eq {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) (a : α) :
    xorList (l.map (fun x => decide (x = a))) = decide (a ∈ l) := by
  induction l with
  | nil => simp [xorList]
  | cons x t ih =>
    rcases List.nodup_cons.mp hl with ⟨hx, ht⟩
    simp only [List.map_cons, xorList_cons, ih ht]
    by_cases hxa : x = a
    · subst hxa; simp [hx]
    · have hne : a ≠ x := Ne.symm hxa
      simp [hxa, hne]

theorem xorList_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Bool) :
    xorList (l₁.map (fun a => xorList (l₂.map (fun b => f a b)))) =
    xorList (l₂.map (fun b => xorList (l₁.map (fun a => f a b)))) := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, xorList_nil]
    symm
    exact xorList_map_const_false l₂
  | cons a t ih =>
    simp only [List.map_cons, xorList_cons, ih]
    rw [← xorList_map_xor l₂ (fun b => f a b) (fun b => xorList (t.map (fun a' => f a' b)))]

/-! ## A1: Kasteleyn bit, ray indicator `chi`, and exact Fubini identity -/

def hitHoriz (p : Cell) (e : GridEdge) : Bool :=
  match e with
  | .horiz r c => decide (c = p.2 ∧ r ≤ p.1)
  | .vert _ _ => false

def kasteleynBit (V : List Cell) (e : GridEdge) : Bool :=
  xorList (V.map (fun p => hitHoriz p e))

def chi (E : List GridEdge) (p : Cell) : Bool :=
  xorList (E.map (fun e => hitHoriz p e))

/-- **A1 (Exact Fubini / Discrete Stokes)**: For ANY finite board `V` and ANY edge list `E`,
    the XOR of Kasteleyn bits along `E` equals the XOR of `chi E` over all cells `p ∈ V`. -/
theorem kasteleyn_fubini (V : List Cell) (E : List GridEdge) :
    xorList (E.map (kasteleynBit V)) = xorList (V.map (chi E)) :=
  xorList_swap E V (fun e p => hitHoriz p e)

theorem chi_perm {E₁ E₂ : List GridEdge} (hp : E₁.Perm E₂) (p : Cell) :
    chi E₁ p = chi E₂ p :=
  xorList_perm (hp.map _)

theorem chi_append (E₁ E₂ : List GridEdge) (p : Cell) :
    chi (E₁ ++ E₂) p = xor (chi E₁ p) (chi E₂ p) := by
  unfold chi
  rw [List.map_append, xorList_append]

theorem chi_vertical_jump {E : List GridEdge} (hn : E.Nodup) (r c : Int) :
    xor (chi E (r + 1, c)) (chi E (r, c)) = decide (GridEdge.horiz (r + 1) c ∈ E) := by
  unfold chi
  rw [← xorList_map_xor]
  have hcongr : xorList (E.map (fun e => xor (hitHoriz (r + 1, c) e) (hitHoriz (r, c) e))) =
      xorList (E.map (fun e => decide (e = GridEdge.horiz (r + 1) c))) := by
    apply xorList_map_congr
    intro e _
    cases e with
    | vert r' c' => simp [hitHoriz]
    | horiz r' c' =>
      simp only [hitHoriz]
      by_cases hc : c' = c
      · subst hc
        by_cases hr1 : r' = r + 1
        · rw [hr1]
          have h1 : r + 1 ≤ r + 1 := Int.le_refl _
          have h2 : ¬ (r + 1 ≤ r) := by omega
          simp [h1, h2]
        · have hiff : (r' ≤ r + 1) ↔ (r' ≤ r) := by omega
          by_cases hr : r' ≤ r
          · simp [hr, hiff.mpr hr, hr1]
          · simp [hr, show ¬ (r' ≤ r + 1) from fun h => hr (hiff.mp h), hr1]
      · simp [hc]
  rw [hcongr, xorList_map_ite_eq hn]

/-! ## Even-degree edge sets and horizontal jump of `chi` -/

def EvenDeg (E : List GridEdge) : Prop :=
  ∀ r c : Int,
    xor (xor (decide (GridEdge.horiz r c ∈ E)) (decide (GridEdge.horiz r (c - 1) ∈ E)))
        (xor (decide (GridEdge.vert r c ∈ E)) (decide (GridEdge.vert (r - 1) c ∈ E))) = false

def edgeMinRow : GridEdge → Int
  | .horiz r _ => r
  | .vert r _ => r

def edgeMaxRow : GridEdge → Int
  | .horiz r _ => r
  | .vert r _ => r + 1

def edgeMinCol : GridEdge → Int
  | .horiz _ c => c
  | .vert _ c => c

theorem exists_row_lower_bound (E : List GridEdge) :
    ∃ r₀ : Int, ∀ e ∈ E, r₀ < edgeMinRow e := by
  induction E with
  | nil => exact ⟨0, by simp⟩
  | cons e t ih =>
    obtain ⟨r₀, hr₀⟩ := ih
    refine ⟨min r₀ (edgeMinRow e - 1), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · have : min r₀ (edgeMinRow x - 1) ≤ edgeMinRow x - 1 := Int.min_le_right _ _
      omega
    · have h1 : min r₀ (edgeMinRow e - 1) ≤ r₀ := Int.min_le_left _ _
      have h2 := hr₀ x ht
      omega

theorem exists_col_lower_bound (E : List GridEdge) :
    ∃ c₀ : Int, ∀ e ∈ E, c₀ < edgeMinCol e := by
  induction E with
  | nil => exact ⟨0, by simp⟩
  | cons e t ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    refine ⟨min c₀ (edgeMinCol e - 1), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · have : min c₀ (edgeMinCol x - 1) ≤ edgeMinCol x - 1 := Int.min_le_right _ _
      omega
    · have h1 : min c₀ (edgeMinCol e - 1) ≤ c₀ := Int.min_le_left _ _
      have h2 := hc₀ x ht
      omega

theorem chi_eq_false_below {E : List GridEdge} {r₀ r c : Int}
    (hb : ∀ e ∈ E, r₀ < edgeMinRow e) (hr : r ≤ r₀) : chi E (r, c) = false := by
  unfold chi
  have hcongr : xorList (E.map (fun e => hitHoriz (r, c) e)) = xorList (E.map (fun _ => false)) := by
    apply xorList_map_congr
    intro e he
    cases e with
    | vert _ _ => rfl
    | horiz r' c' =>
      have hlt := hb (.horiz r' c') he
      simp only [edgeMinRow] at hlt
      simp only [hitHoriz, decide_eq_false_iff_not]
      intro ⟨_, hle⟩; omega
  rw [hcongr, xorList_map_const_false]

theorem chi_eq_false_left {E : List GridEdge} {c₀ r c : Int}
    (hb : ∀ e ∈ E, c₀ < edgeMinCol e) (hc : c ≤ c₀) : chi E (r, c) = false := by
  unfold chi
  have hcongr : xorList (E.map (fun e => hitHoriz (r, c) e)) = xorList (E.map (fun _ => false)) := by
    apply xorList_map_congr
    intro e he
    cases e with
    | vert _ _ => rfl
    | horiz r' c' =>
      have hlt := hb (.horiz r' c') he
      simp only [edgeMinCol] at hlt
      simp only [hitHoriz, decide_eq_false_iff_not]
      intro ⟨heq, _⟩; subst heq; omega
  rw [hcongr, xorList_map_const_false]

theorem chi_horizontal_jump {E : List GridEdge} (hn : E.Nodup) (hev : EvenDeg E) (r c : Int) :
    xor (chi E (r, c)) (chi E (r, c - 1)) = decide (GridEdge.vert r c ∈ E) := by
  obtain ⟨r₀, hr₀⟩ := exists_row_lower_bound E
  by_cases hle : r ≤ r₀
  · rw [chi_eq_false_below hr₀ hle, chi_eq_false_below hr₀ hle]
    have hnot : GridEdge.vert r c ∉ E := by
      intro hm; have := hr₀ _ hm; simp [edgeMinRow] at this; omega
    simp [hnot]
  · have hstep : ∀ k : Nat,
        xor (chi E (r₀ + (k : Int), c)) (chi E (r₀ + (k : Int), c - 1)) =
          decide (GridEdge.vert (r₀ + (k : Int)) c ∈ E) := by
      intro k
      induction k with
      | zero =>
        simp only [Int.ofNat_zero, Int.add_zero]
        rw [chi_eq_false_below hr₀ (Int.le_refl r₀), chi_eq_false_below hr₀ (Int.le_refl r₀)]
        have hnot : GridEdge.vert r₀ c ∉ E := by
          intro hm; have hlt := hr₀ _ hm; simp only [edgeMinRow] at hlt; omega
        simp [hnot]
      | succ k ih =>
        let r' : Int := r₀ + (k : Int)
        have hr1 : r₀ + ((k + 1 : Nat) : Int) = r' + 1 := by omega
        rw [hr1]
        have hv1 := chi_vertical_jump hn r' c
        have hv2 := chi_vertical_jump hn r' (c - 1)
        have he := hev (r' + 1) c
        have hsub : r' + 1 - 1 = r' := by omega
        rw [hsub] at he
        generalize chi E (r' + 1, c) = a at hv1 ⊢
        generalize chi E (r', c) = b at hv1 ih
        generalize chi E (r' + 1, c - 1) = d at hv2 ⊢
        generalize chi E (r', c - 1) = e at hv2 ih
        generalize decide (GridEdge.horiz (r' + 1) c ∈ E) = h1 at hv1 he
        generalize decide (GridEdge.horiz (r' + 1) (c - 1) ∈ E) = h2 at hv2 he
        generalize decide (GridEdge.vert (r' + 1) c ∈ E) = v1 at he ⊢
        generalize decide (GridEdge.vert r' c ∈ E) = v0 at ih he
        cases a <;> cases b <;> cases d <;> cases e <;>
          cases h1 <;> cases h2 <;> cases v1 <;> cases v0 <;> simp_all
    have hk := hstep (r - r₀).toNat
    have heq : r₀ + ((r - r₀).toNat : Int) = r := by omega
    rwa [heq] at hk

theorem chi_eq_false_above {E : List GridEdge} (hn : E.Nodup) (hev : EvenDeg E)
    {r₁ r : Int} (hb : ∀ e ∈ E, edgeMaxRow e ≤ r₁) (hr : r₁ ≤ r) (c : Int) :
    chi E (r, c) = false := by
  obtain ⟨c₀, hc₀⟩ := exists_col_lower_bound E
  by_cases hle : c ≤ c₀
  · exact chi_eq_false_left hc₀ hle
  · have hstep : ∀ k : Nat, chi E (r, c₀ + (k : Int)) = false := by
      intro k
      induction k with
      | zero =>
        simp only [Int.ofNat_zero, Int.add_zero]
        exact chi_eq_false_left hc₀ (Int.le_refl c₀)
      | succ k ih =>
        let c' : Int := c₀ + (k : Int)
        have hc1 : c₀ + ((k + 1 : Nat) : Int) = c' + 1 := by omega
        rw [hc1]
        have hj := chi_horizontal_jump hn hev r (c' + 1)
        have hsub : c' + 1 - 1 = c' := by omega
        rw [hsub, ih] at hj
        have hnot : GridEdge.vert r (c' + 1) ∉ E := by
          intro hm; have := hb _ hm; simp [edgeMaxRow] at this; omega
        simp only [hnot, decide_false, xor_false'] at hj
        exact hj
    have hk := hstep (c - c₀).toNat
    have heq : c₀ + ((c - c₀).toNat : Int) = c := by omega
    rwa [heq] at hk

/-! ## A2: Adjacent cells not incident to `E` have equal `chi E` -/

theorem chi_eq_of_adjacent_not_incident {E : List GridEdge} (hn : E.Nodup) (hev : EvenDeg E)
    {p q : Cell} (hadj : adjacent p q = true)
    (hp : ∀ e ∈ E, e.incident p = false) (hq : ∀ e ∈ E, e.incident q = false) :
    chi E p = chi E q := by
  simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
  rcases p with ⟨r₁, c₁⟩
  rcases q with ⟨r₂, c₂⟩
  dsimp only at hadj
  rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · have hnot : GridEdge.vert r₁ (c₂ + 1) ∉ E := by
      intro hm; have := hp _ hm; simp [GridEdge.incident] at this
    have hj := chi_horizontal_jump hn hev r₁ (c₂ + 1)
    have hsub : c₂ + 1 - 1 = c₂ := by omega
    rw [hsub] at hj
    simp only [hnot, decide_false] at hj
    cases h1 : chi E (r₁, c₂ + 1) <;> cases h2 : chi E (r₁, c₂) <;> simp_all
  · have hnot : GridEdge.vert r₁ (c₁ + 1) ∉ E := by
      intro hm; have := hq _ hm; simp [GridEdge.incident] at this
    have hj := chi_horizontal_jump hn hev r₁ (c₁ + 1)
    have hsub : c₁ + 1 - 1 = c₁ := by omega
    rw [hsub] at hj
    simp only [hnot, decide_false] at hj
    cases h1 : chi E (r₁, c₁) <;> cases h2 : chi E (r₁, c₁ + 1) <;> simp_all
  · have hnot : GridEdge.horiz (r₂ + 1) c₁ ∉ E := by
      intro hm; have := hp _ hm; simp [GridEdge.incident] at this
    have hj := chi_vertical_jump hn r₂ c₁
    simp only [hnot, decide_false] at hj
    cases h1 : chi E (r₂ + 1, c₁) <;> cases h2 : chi E (r₂, c₁) <;> simp_all
  · have hnot : GridEdge.horiz (r₁ + 1) c₁ ∉ E := by
      intro hm; have := hq _ hm; simp [GridEdge.incident] at this
    have hj := chi_vertical_jump hn r₁ c₁
    simp only [hnot, decide_false] at hj
    cases h1 : chi E (r₁, c₁) <;> cases h2 : chi E (r₁ + 1, c₁) <;> simp_all

theorem chi_const_along_path {E : List GridEdge} (hn : E.Nodup) (hev : EvenDeg E) :
    ∀ {path : List Cell} {p q : Cell},
      (∀ i (hi : i + 1 < path.length), adjacent path[i] path[i + 1] = true) →
      (∀ x ∈ path, ∀ e ∈ E, e.incident x = false) →
      path.head? = some p → path.getLast? = some q →
      chi E p = chi E q
  | [], _, _, _, _, hh, _ => by simp at hh
  | [a], p, q, _, _, hh, hl => by
    have hp : a = p := by simpa using hh
    have hq : a = q := by simpa using hl
    subst hp; subst hq; rfl
  | a :: b :: t, p, q, hadj, hnot, hh, hl => by
    have hp : a = p := by simpa using hh
    subst hp
    have hab : adjacent a b = true := hadj 0 (by simp)
    have h1 : chi E a = chi E b :=
      chi_eq_of_adjacent_not_incident hn hev hab
        (hnot a (by simp)) (hnot b (by simp))
    have htail_adj : ∀ i (hi : i + 1 < (b :: t).length), adjacent (b :: t)[i] (b :: t)[i + 1] = true :=
      fun i hi => hadj (i + 1) (by simpa using Nat.succ_lt_succ hi)
    have htail_not : ∀ x ∈ (b :: t), ∀ e ∈ E, e.incident x = false :=
      fun x hx => hnot x (List.mem_cons_of_mem a hx)
    have hlast : (b :: t).getLast? = some q := by simpa [List.getLast?_cons_cons] using hl
    exact h1.trans (chi_const_along_path hn hev htail_adj htail_not rfl hlast)

theorem chi_eq_false_on_path_to_zero {E : List GridEdge} (hn : E.Nodup) (hev : EvenDeg E)
    {path : List Cell}
    (hadj : ∀ i (hi : i + 1 < path.length), adjacent path[i] path[i + 1] = true)
    (hnot : ∀ x ∈ path, ∀ e ∈ E, e.incident x = false)
    {z : Cell} (hz_mem : z ∈ path) (hz_zero : chi E z = false) :
    ∀ x ∈ path, chi E x = false := by
  intro x hx
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨iz, hiz, rfl⟩ := List.mem_iff_getElem.mp hz_mem
  have hwalk : ∀ a b : Nat, (hab : a ≤ b) → (hb : b < path.length) →
      chi E (path[a]'(Nat.lt_of_le_of_lt hab hb)) = chi E path[b] := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; rfl
    | succ b ih =>
      by_cases hab' : a = b + 1
      · subst hab'; rfl
      · have hprev := ih (by omega) (by omega)
        have hstep := chi_eq_of_adjacent_not_incident hn hev (hadj b hb)
          (hnot _ (List.getElem_mem (by omega))) (hnot _ (List.getElem_mem hb))
        exact hprev.trans hstep
  by_cases hle : ix ≤ iz
  · exact (hwalk ix iz hle hiz).trans hz_zero
  · exact (hwalk iz ix (by omega) hix).symm.trans hz_zero

/-! ## A3: Simple grid cycles -/

structure SimpleCycle (vs : List Cell) : Prop where
  nodup : vs.Nodup
  len_ge : 4 ≤ vs.length
  step_adj : ∀ i : Fin vs.length,
    adjacent vs[i.val] (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))) = true

def cycleEdges (vs : List Cell) : List GridEdge :=
  (List.finRange vs.length).map (fun i =>
    edgeOfCells vs[i.val] (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))

theorem adjacent_flip_parity {p q : Cell} (h : adjacent p q = true) :
    (q.1 + q.2) % 2 ≠ (p.1 + p.2) % 2 := by
  simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  omega

theorem SimpleCycle.even_length {vs : List Cell} (hc : SimpleCycle vs) : vs.length % 2 = 0 := by
  have hlen : 4 ≤ vs.length := hc.len_ge
  let p0 := vs[0]'(by omega)
  have hpar : ∀ k : Nat, (hk : k < vs.length) →
      (vs[k].1 + vs[k].2) % 2 = (p0.1 + p0.2 + (k : Int)) % 2 := by
    intro k
    induction k with
    | zero => intro _; simp [p0]
    | succ k ih =>
      intro hk
      have hk' : k < vs.length := by omega
      have hadj := hc.step_adj ⟨k, hk'⟩
      have hmod : (k + 1) % vs.length = k + 1 := Nat.mod_eq_of_lt hk
      simp only [hmod] at hadj
      have hflip := adjacent_flip_parity hadj
      have hprev := ih hk'
      omega
  have hlast := hc.step_adj ⟨vs.length - 1, by omega⟩
  have hmod : (vs.length - 1 + 1) % vs.length = 0 := by
    rw [show vs.length - 1 + 1 = vs.length by omega, Nat.mod_self]
  simp only [hmod] at hlast
  have hflip := adjacent_flip_parity hlast
  have h1 := hpar (vs.length - 1) (by omega)
  change (p0.1 + p0.2) % 2 ≠ ((vs[vs.length - 1]'(by omega)).1 + (vs[vs.length - 1]'(by omega)).2) % 2 at hflip
  omega

theorem SimpleCycle.edges_nodup {vs : List Cell} (hc : SimpleCycle vs) : (cycleEdges vs).Nodup := by
  unfold cycleEdges
  apply nodup_map_of_injective
  · intro i j heq
    have hi := hc.step_adj i
    have hj := hc.step_adj j
    have hiff := (edgeOfCells_eq_iff hi hj).mp heq
    have hlen := hc.len_ge
    rcases hiff with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (getElem_inj_of_nodup hc.nodup i.isLt j.isLt h1)
    · have hi1 : i.val = (j.val + 1) % vs.length := getElem_inj_of_nodup hc.nodup i.isLt _ h1
      have hj1 : (i.val + 1) % vs.length = j.val := getElem_inj_of_nodup hc.nodup _ j.isLt h2
      exfalso
      have hmod1 : (i.val + 1) % vs.length = ((j.val + 1) % vs.length + 1) % vs.length := by rw [hi1]
      have hmod2 : ((j.val + 1) % vs.length + 1) % vs.length = (j.val + 2) % vs.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hj1, hmod2] at hmod1
      have hltj : j.val < vs.length := j.isLt
      by_cases h2lt : j.val + 2 < vs.length
      · rw [Nat.mod_eq_of_lt h2lt] at hmod1; omega
      · have hsub : (j.val + 2) % vs.length = j.val + 2 - vs.length := by
          have heq' : j.val + 2 = vs.length + (j.val + 2 - vs.length) := by omega
          conv => lhs; rw [heq']
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod1; omega
  · exact nodup_finRange_kc vs.length

theorem SimpleCycle.mem_iff_incident_edge {vs : List Cell} (hc : SimpleCycle vs) (x : Cell) :
    x ∈ vs ↔ ∃ e ∈ cycleEdges vs, e.incident x = true := by
  have h4 := hc.len_ge
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨edgeOfCells vs[i] (vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega))), ?_, ?_⟩
    · unfold cycleEdges
      exact List.mem_map.mpr ⟨⟨i, hi⟩, mem_finRange_kc _, rfl⟩
    · exact edgeOfCells_incident_left (hc.step_adj ⟨i, hi⟩)
  · rintro ⟨e, he, hinc⟩
    unfold cycleEdges at he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    rcases (edgeOfCells_incident_iff (hc.step_adj i)).mp hinc with rfl | rfl
    · exact List.getElem_mem i.isLt
    · exact List.getElem_mem (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))

theorem SimpleCycle.not_incident_of_not_mem {vs : List Cell} (hc : SimpleCycle vs) {x : Cell}
    (hx : x ∉ vs) : ∀ e ∈ cycleEdges vs, e.incident x = false := by
  intro e he
  apply Bool.eq_false_iff.mpr
  intro ht
  exact hx ((hc.mem_iff_incident_edge x).mpr ⟨e, he, ht⟩)

theorem SimpleCycle.edgeMaxRow_le {vs : List Cell} (hc : SimpleCycle vs) {r₁ : Int}
    (hr : ∀ p ∈ vs, p.1 ≤ r₁) : ∀ e ∈ cycleEdges vs, edgeMaxRow e ≤ r₁ := by
  intro e he
  unfold cycleEdges at he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  have hp1 : vs[i.val].1 ≤ r₁ := hr _ (List.getElem_mem i.isLt)
  have hp2 : (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))).1 ≤ r₁ :=
    hr _ (List.getElem_mem _)
  have hadj := hc.step_adj i
  simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
  unfold edgeOfCells
  rcases hadj with ⟨hreq, _⟩ | ⟨_, h1 | h1⟩
  · simp [hreq, edgeMaxRow]; exact hp2
  · have hne : (vs[i.val].1 == (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))).1) = false := by
      simp; omega
    have hnot : ¬ (vs[i.val].1 ≤ (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))).1) := by omega
    simp [hne, hnot, edgeMaxRow]; omega
  · have hne : (vs[i.val].1 == (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))).1) = false := by
      simp; omega
    have hle : vs[i.val].1 ≤ (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))).1 := by omega
    simp [hne, hle, edgeMaxRow]; omega

theorem SimpleCycle.evenDeg {vs : List Cell} (hc : SimpleCycle vs) : EvenDeg (cycleEdges vs) := by
  intro r c
  let p : Cell := (r, c)
  let four : List GridEdge := [.horiz r c, .horiz r (c - 1), .vert r c, .vert (r - 1) c]
  have hfour_nodup : four.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, ?_⟩
    · intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, GridEdge.horiz.injEq, reduceCtorEq] at hm
      omega
    · apply List.nodup_cons.mpr
      refine ⟨?_, ?_⟩
      · intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hm
      · apply List.nodup_cons.mpr
        refine ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, GridEdge.vert.injEq] at hm
        omega
  have hfour_inc : ∀ e : GridEdge, e.incident p = true ↔ e ∈ four := by
    intro e
    cases e with
    | horiz r' c' =>
      simp only [GridEdge.incident, p, four, List.mem_cons, List.not_mem_nil, or_false,
        Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq, GridEdge.horiz.injEq, reduceCtorEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, hc⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, by omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, by omega⟩
    | vert r' c' =>
      simp only [GridEdge.incident, p, four, List.mem_cons, List.not_mem_nil, or_false,
        Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq, GridEdge.vert.injEq, reduceCtorEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hr, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))
      · rintro (h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · cases h
        · cases h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨by omega, rfl⟩
  have hgoal_eq : xor (xor (decide (GridEdge.horiz r c ∈ cycleEdges vs)) (decide (GridEdge.horiz r (c - 1) ∈ cycleEdges vs)))
        (xor (decide (GridEdge.vert r c ∈ cycleEdges vs)) (decide (GridEdge.vert (r - 1) c ∈ cycleEdges vs))) =
      xorList (four.map (fun e => decide (e ∈ cycleEdges vs))) := by
    simp only [four, List.map_cons, List.map_nil, xorList_cons, xorList_nil]
    cases decide (GridEdge.horiz r c ∈ cycleEdges vs) <;>
      cases decide (GridEdge.horiz r (c - 1) ∈ cycleEdges vs) <;>
      cases decide (GridEdge.vert r c ∈ cycleEdges vs) <;>
      cases decide (GridEdge.vert (r - 1) c ∈ cycleEdges vs) <;> rfl
  rw [hgoal_eq]
  have hswap : xorList (four.map (fun e => decide (e ∈ cycleEdges vs))) =
      xorList ((cycleEdges vs).map (fun e => e.incident p)) := by
    calc xorList (four.map (fun e => decide (e ∈ cycleEdges vs)))
        = xorList (four.map (fun e => xorList ((cycleEdges vs).map (fun e' => decide (e' = e))))) := by
          apply xorList_map_congr; intro e _
          exact (xorList_map_ite_eq hc.edges_nodup e).symm
      _ = xorList ((cycleEdges vs).map (fun e' => xorList (four.map (fun e => decide (e' = e))))) :=
          xorList_swap four (cycleEdges vs) (fun e e' => decide (e' = e))
      _ = xorList ((cycleEdges vs).map (fun e' => e'.incident p)) := by
          apply xorList_map_congr; intro e' _
          have h1 : xorList (four.map (fun e => decide (e' = e))) =
              xorList (four.map (fun e => decide (e = e'))) := by
            apply xorList_map_congr; intro e _; simp [eq_comm]
          rw [h1, xorList_map_ite_eq hfour_nodup e']
          exact Bool.eq_iff_iff.mpr (by simp [hfour_inc e'])
  rw [hswap]
  unfold cycleEdges
  rw [List.map_map]
  have hn4 : 4 ≤ vs.length := hc.len_ge
  by_cases hp : p ∈ vs
  · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
    let n := vs.length
    let prev : Fin n := ⟨(k + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    let curr : Fin n := ⟨k, hk⟩
    have hprev_ne : prev ≠ curr := by
      intro h
      have hv := congrArg Fin.val h
      simp only [prev, curr] at hv
      have hmod : (k + n - 1) % n = if k = 0 then n - 1 else k - 1 := by
        by_cases hk0 : k = 0
        · subst hk0; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        · have heq' : k + n - 1 = n + (k - 1) := by omega
          rw [heq', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simp [hk0]
      rw [hmod] at hv
      split at hv <;> omega
    have hprev_next : (prev.val + 1) % n = k := by
      simp only [prev]
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : (0 + n - 1) % n = n - 1 := by
          rw [show 0 + n - 1 = n - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self]
      · have h1 : (k + n - 1) % n = k - 1 := by
          rw [show k + n - 1 = n + (k - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
    have hcongr : xorList ((List.finRange vs.length).map
          ((fun e => e.incident p) ∘ fun i : Fin vs.length =>
            edgeOfCells vs[i.val] (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))) =
        xorList ((List.finRange n).map (fun i : Fin n => xor (decide (i = curr)) (decide (i = prev)))) := by
      apply xorList_map_congr; intro i _
      dsimp only [Function.comp_apply]
      have hiff := edgeOfCells_incident_iff (x := p) (hc.step_adj i)
      have hleft : p = vs[i.val] ↔ i = curr := by
        rw [← hpk]
        constructor
        · intro h; exact Fin.ext (getElem_inj_of_nodup hc.nodup i.isLt hk h.symm)
        · intro h; subst h; rfl
      have hright : p = vs[(i.val + 1) % n]'(Nat.mod_lt _ (by omega)) ↔ i = prev := by
        rw [← hpk]
        constructor
        · intro h
          have heq := getElem_inj_of_nodup hc.nodup (Nat.mod_lt _ (by omega)) hk h.symm
          apply Fin.ext
          simp only [prev]
          by_cases hk0 : k = 0
          · subst hk0
            have h1 : (0 + n - 1) % n = n - 1 := by
              rw [show 0 + n - 1 = n - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
            rw [h1]
            by_cases hi : i.val + 1 < n
            · rw [Nat.mod_eq_of_lt hi] at heq; omega
            · omega
          · have h1 : (k + n - 1) % n = k - 1 := by
              rw [show k + n - 1 = n + (k - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            by_cases hi : i.val + 1 < n
            · rw [Nat.mod_eq_of_lt hi] at heq; omega
            · have : i.val + 1 = n := by omega
              rw [this, Nat.mod_self] at heq; omega
        · intro h; subst h; simp only [hprev_next]
      by_cases hc1 : i = curr
      · subst hc1
        have hne : curr ≠ prev := hprev_ne.symm
        simp only [hne, decide_true, decide_false, Bool.xor_false]
        exact hiff.mpr (Or.inl (hleft.mpr rfl))
      · by_cases hp1 : i = prev
        · subst hp1
          simp only [hprev_ne, decide_true, decide_false, Bool.false_xor]
          exact hiff.mpr (Or.inr (hright.mpr rfl))
        · simp only [hc1, hp1, decide_false, Bool.xor_false]
          apply Bool.eq_false_iff.mpr
          intro ht
          rcases hiff.mp ht with h | h
          · exact hc1 (hleft.mp h)
          · exact hp1 (hright.mp h)
    rw [hcongr, xorList_map_xor, xorList_map_ite_eq (nodup_finRange_kc n),
        xorList_map_ite_eq (nodup_finRange_kc n)]
    simp [mem_finRange_kc]
  · have hz : xorList ((List.finRange vs.length).map
          ((fun e => e.incident p) ∘ fun i : Fin vs.length =>
            edgeOfCells vs[i.val] (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))) =
        xorList ((List.finRange vs.length).map (fun _ => false)) := by
      apply xorList_map_congr; intro i _
      dsimp only [Function.comp_apply]
      apply Bool.eq_false_iff.mpr
      intro ht
      rcases (edgeOfCells_incident_iff (hc.step_adj i)).mp ht with h1 | h2
      · exact hp (h1 ▸ List.getElem_mem i.isLt)
      · exact hp (h2 ▸ List.getElem_mem _)
    rw [hz, xorList_map_const_false]

/-! ## Rotation and reversal of a simple cycle -/

theorem SimpleCycle.rotate {vs : List Cell} (hc : SimpleCycle vs) (k : Nat) :
    SimpleCycle (listRotate vs k) ∧ (cycleEdges (listRotate vs k)).Perm (cycleEdges vs) := by
  have hlen : (listRotate vs k).length = vs.length := listRotate_length vs k
  have h4 : 4 ≤ vs.length := hc.len_ge
  have hmod_step : ∀ (x : Nat), (((x + 1) % (listRotate vs k).length) + k) % vs.length =
      (((x + k) % vs.length) + 1) % vs.length := by
    intro x
    rw [hlen, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : ((x + k) % vs.length + 1) % vs.length = (x + k + 1) % vs.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]; congr 1; omega
  have hsc : SimpleCycle (listRotate vs k) := by
    refine ⟨listRotate_nodup hc.nodup k, by omega, ?_⟩
    intro i
    rw [listRotate_getElem k i.isLt, listRotate_getElem k (Nat.mod_lt _ (by omega))]
    simp only [hmod_step i.val]
    exact hc.step_adj ⟨(i.val + k) % vs.length, Nat.mod_lt _ (by omega)⟩
  refine ⟨hsc, ?_⟩
  apply perm_of_nodup_mem_iff_kc hsc.edges_nodup hc.edges_nodup
  intro e
  unfold cycleEdges
  simp only [List.mem_map, mem_finRange_kc, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⟨(i.val + k) % vs.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [listRotate_getElem k i.isLt, listRotate_getElem k (Nat.mod_lt _ (by omega))]
    simp only [hmod_step i.val]
  · rintro ⟨j, rfl⟩
    let n := vs.length
    have hn : 0 < n := by omega
    let iVal := (j.val + n - (k % n)) % n
    have hi_lt : iVal < (listRotate vs k).length := by rw [hlen]; exact Nat.mod_lt _ hn
    refine ⟨⟨iVal, hi_lt⟩, ?_⟩
    rw [listRotate_getElem k hi_lt, listRotate_getElem k (Nat.mod_lt _ (by omega))]
    have hi_k : (iVal + k) % vs.length = j.val := by
      simp only [iVal, n]
      have hkmod : k = vs.length * (k / vs.length) + k % vs.length := (Nat.div_add_mod k vs.length).symm
      have hklt : k % vs.length < vs.length := Nat.mod_lt _ hn
      have hmul : vs.length * (1 + k / vs.length) = vs.length + vs.length * (k / vs.length) := by
        rw [Nat.mul_add, Nat.mul_one]
      calc ((j.val + vs.length - k % vs.length) % vs.length + k) % vs.length
          = (j.val + vs.length - k % vs.length + k) % vs.length := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (j.val + vs.length * (1 + k / vs.length)) % vs.length := by congr 1; omega
        _ = j.val % vs.length := by rw [Nat.add_mul_mod_self_left]
        _ = j.val := Nat.mod_eq_of_lt j.isLt
    have hi1_k : (((iVal + 1) % (listRotate vs k).length) + k) % vs.length = (j.val + 1) % vs.length := by
      rw [hmod_step iVal, hi_k]
    simp only [hi_k, hi1_k]

theorem SimpleCycle.reverse {vs : List Cell} (hc : SimpleCycle vs) :
    SimpleCycle vs.reverse ∧ (cycleEdges vs.reverse).Perm (cycleEdges vs) := by
  have hlen : vs.reverse.length = vs.length := List.length_reverse
  have h4 : 4 ≤ vs.length := hc.len_ge
  have hmod_lt : ∀ x : Nat, x + 1 < vs.length → (x + 1) % vs.reverse.length = x + 1 := by
    intro x hx; rw [hlen]; exact Nat.mod_eq_of_lt hx
  have hmod_eq : ∀ x : Nat, x = vs.length - 1 → (x + 1) % vs.reverse.length = 0 := by
    intro x hx; rw [hlen, show x + 1 = vs.length by omega, Nat.mod_self]
  have hsc : SimpleCycle vs.reverse := by
    refine ⟨(List.reverse_perm vs).nodup_iff.mpr hc.nodup, by omega, ?_⟩
    intro i
    rw [List.getElem_reverse, List.getElem_reverse]
    by_cases hi : i.val + 1 < vs.length
    · simp only [hmod_lt i.val hi]
      let j := vs.length - 1 - (i.val + 1)
      have hj1 : (j + 1) % vs.length = vs.length - 1 - i.val := by
        rw [show j + 1 = vs.length - 1 - i.val by omega]; exact Nat.mod_eq_of_lt (by omega)
      have hstep := hc.step_adj ⟨j, by omega⟩
      simp only [hj1] at hstep
      rw [adjacent_comm]; exact hstep
    · have hi_eq : i.val = vs.length - 1 := by omega
      have hsub0 : vs.length - 1 - (i.val + 1) % vs.reverse.length = vs.length - 1 := by
        rw [hmod_eq i.val hi_eq]; omega
      simp only [hsub0]
      simp only [hi_eq, Nat.sub_self]
      have hstep := hc.step_adj ⟨vs.length - 1, by omega⟩
      have hmodn : (vs.length - 1 + 1) % vs.length = 0 := by rw [show vs.length - 1 + 1 = vs.length by omega, Nat.mod_self]
      simp only [hmodn] at hstep
      rw [adjacent_comm]; exact hstep
  refine ⟨hsc, ?_⟩
  apply perm_of_nodup_mem_iff_kc hsc.edges_nodup hc.edges_nodup
  intro e
  unfold cycleEdges
  simp only [List.mem_map, mem_finRange_kc, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [List.getElem_reverse, List.getElem_reverse]
    by_cases hi : i.val + 1 < vs.length
    · simp only [hmod_lt i.val hi]
      let j := vs.length - 1 - (i.val + 1)
      have hj1 : (j + 1) % vs.length = vs.length - 1 - i.val := by
        rw [show j + 1 = vs.length - 1 - i.val by omega]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨j, by omega⟩, ?_⟩
      simp only [hj1]
      exact edgeOfCells_comm (by simpa [hj1] using hc.step_adj ⟨j, by omega⟩)
    · have hi_eq : i.val = vs.length - 1 := by omega
      have hsub0 : vs.length - 1 - (i.val + 1) % vs.reverse.length = vs.length - 1 := by
        rw [hmod_eq i.val hi_eq]; omega
      simp only [hsub0]
      simp only [hi_eq, Nat.sub_self]
      refine ⟨⟨vs.length - 1, by omega⟩, ?_⟩
      have hmodn : (vs.length - 1 + 1) % vs.length = 0 := by rw [show vs.length - 1 + 1 = vs.length by omega, Nat.mod_self]
      have hstep := hc.step_adj ⟨vs.length - 1, by omega⟩
      simp only [hmodn] at hstep ⊢
      exact edgeOfCells_comm hstep
  · rintro ⟨j, rfl⟩
    by_cases hj : j.val + 1 < vs.length
    · let iVal := vs.length - 1 - (j.val + 1)
      refine ⟨⟨iVal, by rw [hlen]; omega⟩, ?_⟩
      rw [List.getElem_reverse, List.getElem_reverse]
      have hmod1 : (iVal + 1) % vs.reverse.length = vs.length - 1 - j.val := by
        rw [hlen, show iVal + 1 = vs.length - 1 - j.val by omega]; exact Nat.mod_eq_of_lt (by omega)
      have hmod2 : (j.val + 1) % vs.length = j.val + 1 := Nat.mod_eq_of_lt hj
      simp only [hmod1, hmod2]
      have h1 : vs.length - 1 - iVal = j.val + 1 := by omega
      have h2 : vs.length - 1 - (vs.length - 1 - j.val) = j.val := by omega
      simp only [h1, h2]
      exact (edgeOfCells_comm (by simpa [hmod2] using hc.step_adj j)).symm
    · have hj_eq : j.val = vs.length - 1 := by omega
      refine ⟨⟨vs.length - 1, by rw [hlen]; omega⟩, ?_⟩
      rw [List.getElem_reverse, List.getElem_reverse]
      have hsub0 : vs.length - 1 - (vs.length - 1 + 1) % vs.reverse.length = vs.length - 1 := by
        rw [hmod_eq (vs.length - 1) rfl]; omega
      have hmod2 : (j.val + 1) % vs.length = 0 := by
        rw [show j.val + 1 = vs.length by omega, Nat.mod_self]
      have hstep := hc.step_adj j
      dsimp only
      simp only [hsub0, hmod2]
      simp only [hmod2] at hstep
      simp only [hj_eq, Nat.sub_self] at hstep ⊢
      exact (edgeOfCells_comm hstep).symm

/-! ## Normalizing a simple cycle to expose a maximal top horizontal run -/

theorem exists_maxRow_minCol {vs : List Cell} (hne : vs ≠ []) :
    ∃ p ∈ vs, (∀ q ∈ vs, q.1 ≤ p.1) ∧ (∀ q ∈ vs, q.1 = p.1 → p.2 ≤ q.2) := by
  induction vs with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, by simp, fun q hq => by simp at hq; subst hq; omega, fun q hq _ => by simp at hq; subst hq; omega⟩
    | cons b t' =>
      obtain ⟨m, hm, hmax, hmin⟩ := ih (by simp)
      by_cases h1 : m.1 < a.1
      · exact ⟨a, by simp, fun q hq => by
          rcases List.mem_cons.mp hq with rfl | ht
          · omega
          · have := hmax q ht; omega,
          fun q hq hqr => by
          rcases List.mem_cons.mp hq with rfl | ht
          · omega
          · have := hmax q ht; omega⟩
      · by_cases h2 : a.1 = m.1 ∧ a.2 ≤ m.2
        · exact ⟨a, by simp, fun q hq => by
            rcases List.mem_cons.mp hq with rfl | ht
            · omega
            · have := hmax q ht; omega,
            fun q hq hqr => by
            rcases List.mem_cons.mp hq with rfl | ht
            · omega
            · have := hmin q ht (by omega); omega⟩
        · exact ⟨m, List.mem_cons_of_mem a hm, fun q hq => by
            rcases List.mem_cons.mp hq with rfl | ht
            · omega
            · exact hmax q ht,
            fun q hq hqr => by
            rcases List.mem_cons.mp hq with rfl | ht
            · omega
            · exact hmin q ht hqr⟩

theorem SimpleCycle.normalize_top_run {vs : List Cell} (hc : SimpleCycle vs) :
    ∃ (ws : List Cell) (r_max c₁ : Int) (d : Nat) (_ : 1 ≤ d) (hd3 : d + 3 ≤ ws.length),
      ws.Perm vs ∧
      SimpleCycle ws ∧
      (cycleEdges ws).Perm (cycleEdges vs) ∧
      (∀ q ∈ ws, q.1 ≤ r_max) ∧
      (∀ i : Nat, (hi : i ≤ d) → ws[i + 1]'(by omega) = (r_max, c₁ + (i : Int))) ∧
      ws[0]'(by omega) = (r_max - 1, c₁) ∧
      ws[d + 2]'(by omega) = (r_max - 1, c₁ + (d : Int)) := by
  have h4 : 4 ≤ vs.length := hc.len_ge
  have hne : vs ≠ [] := by intro h; subst h; simp at h4
  obtain ⟨p, hp, hmax, hmin⟩ := exists_maxRow_minCol hne
  obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
  let n := vs.length
  let rot1 := (k + n - 1) % n
  let ws0 := listRotate vs rot1
  obtain ⟨hc0, hedge0⟩ := hc.rotate rot1
  have hperm0 : ws0.Perm vs := listRotate_perm vs rot1
  have hlen0 : ws0.length = n := listRotate_length vs rot1
  have h0lt : 0 < ws0.length := by omega
  have h1lt : 1 < ws0.length := by omega
  have h2lt : 2 < ws0.length := by omega
  have hp_at_1 : ws0[1]'h1lt = p := by
    rw [listRotate_getElem rot1 h1lt]
    have hidx : (1 + rot1) % vs.length = k := by
      simp only [rot1, n]
      by_cases hk0 : k = 0
      · subst hk0
        have : (0 + vs.length - 1) % vs.length = vs.length - 1 := by
          rw [show 0 + vs.length - 1 = vs.length - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [this, show 1 + (vs.length - 1) = vs.length by omega, Nat.mod_self]
      · have : (k + vs.length - 1) % vs.length = k - 1 := by
          rw [show k + vs.length - 1 = vs.length + (k - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [this, show 1 + (k - 1) = k by omega, Nat.mod_eq_of_lt hk]
    simp only [hidx, hpk]
  have hadj01 : adjacent (ws0[0]'h0lt) p = true := by
    have h := hc0.step_adj ⟨0, h0lt⟩
    have hm : (0 + 1) % ws0.length = 1 := Nat.mod_eq_of_lt h1lt
    change adjacent (ws0[0]'h0lt) (ws0[(0 + 1) % ws0.length]'(Nat.mod_lt _ (by omega))) = true at h
    simp only [hm, hp_at_1] at h
    exact h
  have hadj12 : adjacent p (ws0[2]'h2lt) = true := by
    have h := hc0.step_adj ⟨1, h1lt⟩
    have hm : (1 + 1) % ws0.length = 2 := Nat.mod_eq_of_lt h2lt
    change adjacent (ws0[1]'h1lt) (ws0[(1 + 1) % ws0.length]'(Nat.mod_lt _ (by omega))) = true at h
    simp only [hm, hp_at_1] at h
    exact h
  have hne02 : ws0[0]'h0lt ≠ ws0[2]'h2lt := by
    intro h; have := getElem_inj_of_nodup hc0.nodup h0lt h2lt h; omega
  have hnb_cases : ∀ q ∈ ws0, adjacent p q = true → q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) := by
    intro q hq hadj
    have hq_vs : q ∈ vs := hperm0.mem_iff.mp hq
    have hq_row := hmax q hq_vs
    simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
    rcases hadj with ⟨hr, hc' | hc'⟩ | ⟨hc', hr | hr⟩
    · have hcol := hmin q hq_vs hr.symm; omega
    · exact Or.inr (Prod.ext hr.symm (by omega))
    · exact Or.inl (Prod.ext (by omega) hc'.symm)
    · omega
  have h0_cases := hnb_cases (ws0[0]'h0lt) (List.getElem_mem _) (by rw [adjacent_comm]; exact hadj01)
  have h2_cases := hnb_cases (ws0[2]'h2lt) (List.getElem_mem _) hadj12
  have horient' : ∃ ws : List Cell,
      ∃ (hlen : ws.length = n),
        ws.Perm vs ∧ SimpleCycle ws ∧ (cycleEdges ws).Perm (cycleEdges vs) ∧
        ws[0]'(by omega) = (p.1 - 1, p.2) ∧
        ws[1]'(by omega) = p ∧
        ws[2]'(by omega) = (p.1, p.2 + 1) := by
    rcases h0_cases with h0 | h0
    · rcases h2_cases with h2 | h2
      · exact absurd (h0.trans h2.symm) hne02
      · exact ⟨ws0, hlen0, hperm0, hc0, hedge0, h0, hp_at_1, h2⟩
    · rcases h2_cases with h2 | h2
      · let wsRev := ws0.reverse
        obtain ⟨hcR, hedgeR⟩ := hc0.reverse
        let ws1 := listRotate wsRev (n - 3)
        obtain ⟨hc1, hedge1⟩ := hcR.rotate (n - 3)
        have hlen1 : ws1.length = n := by rw [listRotate_length, List.length_reverse, hlen0]
        have hperm1 : ws1.Perm vs := (listRotate_perm _ _).trans ((List.reverse_perm ws0).trans hperm0)
        have hget1 : ∀ idx (hidx : idx < 3), ws1[idx]'(by omega) = ws0[2 - idx]'(by omega) := by
          intro idx hidx
          have hlt1 : idx < (listRotate wsRev (n - 3)).length := by rw [listRotate_length, List.length_reverse, hlen0]; omega
          simp only [ws1]
          rw [listRotate_getElem (n - 3) hlt1, List.getElem_reverse]
          have hmod : (idx + (n - 3)) % wsRev.length = idx + n - 3 := by
            simp only [wsRev]; rw [List.length_reverse, hlen0]
            rw [show idx + (n - 3) = idx + n - 3 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod, hlen0]
          congr 1; omega
        refine ⟨ws1, hlen1, hperm1, hc1, hedge1.trans (hedgeR.trans hedge0), ?_, ?_, ?_⟩
        · simpa [hget1 0 (by omega)] using h2
        · simpa [hget1 1 (by omega)] using hp_at_1
        · simpa [hget1 2 (by omega)] using h0
      · exact absurd (h0.trans h2.symm) hne02
  obtain ⟨ws, hlenW, hperm, hcW, hedgeW, hw0, hw1, hw2⟩ := horient'
  have hmaxW : ∀ q ∈ ws, q.1 ≤ p.1 := fun q hq => hmax q (hperm.mem_iff.mp hq)
  have hex_drop : ∃ t : Nat, ∃ (ht : t < n), 2 ≤ t ∧ (ws[t]'(by omega)).1 < p.1 := by
    refine ⟨n - 1, by omega, by omega, ?_⟩
    have hadj := hcW.step_adj ⟨n - 1, by omega⟩
    have hm : (n - 1 + 1) % ws.length = 0 := by rw [hlenW, show n - 1 + 1 = n by omega, Nat.mod_self]
    simp only [hm, hw0] at hadj
    have hle := hmaxW (ws[n - 1]'(by omega)) (List.getElem_mem _)
    by_cases heq : (ws[n - 1]'(by omega)).1 = p.1
    · exfalso
      simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
      have hcol : (ws[n - 1]'(by omega)).2 = p.2 := by omega
      have hpt : ws[n - 1]'(by omega) = ws[1]'(by omega) := by
        rw [hw1]; exact Prod.ext heq hcol
      have := getElem_inj_of_nodup hcW.nodup (by omega) (by omega) hpt
      omega
    · omega
  have hmin_drop : ∀ m : Nat, (hm : m < ws.length) →
      (∃ t : Nat, ∃ (ht : t ≤ m), 2 ≤ t ∧ (ws[t]'(by omega)).1 < p.1) →
      ∃ t : Nat, ∃ (ht : t ≤ m), 2 ≤ t ∧ (ws[t]'(by omega)).1 < p.1 ∧
        ∀ s : Nat, 1 ≤ s → (hs : s < t) → (ws[s]'(by omega)).1 = p.1 := by
    intro m
    induction m with
    | zero => rintro _ ⟨t, ht1, ht2, _⟩; omega
    | succ m ih =>
      intro hm hex
      by_cases hprev : ∃ t : Nat, ∃ (ht : t ≤ m), 2 ≤ t ∧ (ws[t]'(by omega)).1 < p.1
      · obtain ⟨t, ht1, ht2, hlt, hall⟩ := ih (by omega) hprev
        exact ⟨t, by omega, ht2, hlt, hall⟩
      · obtain ⟨t, ht1, ht2, hlt⟩ := hex
        have hteq : t = m + 1 := by
          by_cases hle : t ≤ m
          · exact absurd ⟨t, hle, ht2, hlt⟩ hprev
          · omega
        subst hteq
        refine ⟨m + 1, Nat.le_refl _, ht2, hlt, ?_⟩
        intro s hs1 hs2
        by_cases hs : s = 1
        · subst hs; rw [hw1]
        · have hle := hmaxW (ws[s]'(by omega)) (List.getElem_mem _)
          by_cases hlt' : (ws[s]'(by omega)).1 < p.1
          · exact absurd ⟨s, by omega, by omega, hlt'⟩ hprev
          · omega
  obtain ⟨t0, ht0_lt, ht2, ht_lt, hrow_eq⟩ :=
    hmin_drop (ws.length - 1) (by omega) (by obtain ⟨t, ht1, ht2, hlt⟩ := hex_drop; exact ⟨t, by omega, ht2, hlt⟩)
  have ht3 : 3 ≤ t0 := by
    by_cases h2 : t0 = 2
    · subst h2; rw [hw2] at ht_lt; simp at ht_lt
    · omega
  let d := t0 - 2
  have hd1 : 1 ≤ d := by omega
  have hd_eq : d + 2 = t0 := by omega
  have hd3 : d + 3 ≤ ws.length := by omega
  have hrun_all : ∀ k : Nat, (hk : k ≤ d) → ∀ i : Nat, (hi : i ≤ k) →
      ws[i + 1]'(by omega) = (p.1, p.2 + (i : Int)) := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      have hi0 : i = 0 := by omega
      subst hi0; simpa using hw1
    | succ k ih =>
      intro hk i hi
      by_cases hik : i ≤ k
      · exact ih (by omega) i hik
      · have hieq : i = k + 1 := by omega
        subst hieq
        by_cases hk0 : k = 0
        · subst hk0; simpa using hw2
        · have hprev := ih (by omega) k (Nat.le_refl k)
          have hprev2 := ih (by omega) (k - 1) (by omega)
          have hadj := hcW.step_adj ⟨k + 1, by omega⟩
          have hm : (k + 1 + 1) % ws.length = k + 2 := Nat.mod_eq_of_lt (by omega)
          simp only [hm, hprev] at hadj
          have hrow := hrow_eq (k + 2) (by omega) (by omega)
          simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
          rcases hadj with ⟨_, hcol | hcol⟩ | ⟨_, hrx | hrx⟩
          · exfalso
            have heq_back : ws[k + 2]'(by omega) = ws[(k - 1) + 1]'(by omega) := by
              rw [hprev2]; exact Prod.ext hrow (by omega)
            have := getElem_inj_of_nodup hcW.nodup (by omega) (by omega) heq_back
            omega
          · change ws[k + 2]'(by omega) = (p.1, p.2 + ((k + 1 : Nat) : Int))
            exact Prod.ext hrow (by omega)
          · omega
          · omega
  have hrun : ∀ i : Nat, (hi : i ≤ d) → ws[i + 1]'(by omega) = (p.1, p.2 + (i : Int)) :=
    fun i hi => hrun_all d (Nat.le_refl d) i hi
  have hdrop_pt : ws[d + 2]'(by omega) = (p.1 - 1, p.2 + (d : Int)) := by
    have hlast := hrun d (Nat.le_refl d)
    have hadj := hcW.step_adj ⟨d + 1, by omega⟩
    have hm : (d + 1 + 1) % ws.length = d + 2 := Nat.mod_eq_of_lt (by omega)
    simp only [hm, hlast] at hadj
    have hlt_d : (ws[d + 2]'(by omega)).1 < p.1 := by
      have : d + 2 = t0 := by omega
      simpa [this] using ht_lt
    simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
    exact Prod.ext (by omega) (by omega)
  exact ⟨ws, p.1, p.2, d, hd1, hd3, hperm, hcW, hedgeW, hmaxW, hrun, hw0, hdrop_pt⟩

/-! ## Base case: Unit square -/

theorem unit_square_boundary_chi (r c : Int) :
    let sq : List Cell := [(r, c), (r + 1, c), (r + 1, c + 1), (r, c + 1)]
    xorList (sq.map (chi (cycleEdges sq))) = true := by
  intro sq
  have he0 : edgeOfCells (r, c) (r + 1, c) = .vert r c := by
    unfold edgeOfCells
    have h1 : (r == r + 1) = false := by simp; omega
    have h2 : r ≤ r + 1 := by omega
    simp [h1, h2]
  have he1 : edgeOfCells (r + 1, c) (r + 1, c + 1) = .horiz (r + 1) c := by
    unfold edgeOfCells
    have h2 : c ≤ c + 1 := by omega
    simp [h2]
  have he2 : edgeOfCells (r + 1, c + 1) (r, c + 1) = .vert r (c + 1) := by
    unfold edgeOfCells
    have h1 : (r + 1 == r) = false := by simp; omega
    have h2 : ¬ (r + 1 ≤ r) := by omega
    simp [h1, h2]
  have he3 : edgeOfCells (r, c + 1) (r, c) = .horiz r c := by
    unfold edgeOfCells
    have h2 : ¬ (c + 1 ≤ c) := by omega
    simp [h2]
  have hce : cycleEdges sq = [.vert r c, .horiz (r + 1) c, .vert r (c + 1), .horiz r c] := by
    have hfr4 : List.finRange 4 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := rfl
    unfold cycleEdges
    change ((List.finRange 4).map (fun i : Fin 4 =>
      edgeOfCells (sq[i.val]'(by simp [sq])) (sq[(i.val + 1) % 4]'(by simp [sq]; exact Nat.mod_lt (i.val + 1) (by omega : 0 < 4))))) = _
    rw [hfr4]
    simp only [List.map_cons, List.map_nil]
    change [edgeOfCells (r, c) (r + 1, c), edgeOfCells (r + 1, c) (r + 1, c + 1),
            edgeOfCells (r + 1, c + 1) (r, c + 1), edgeOfCells (r, c + 1) (r, c)] = _
    rw [he0, he1, he2, he3]
  rw [hce]
  have hc0 : chi [.vert r c, .horiz (r + 1) c, .vert r (c + 1), .horiz r c] (r, c) = true := by
    simp only [chi, List.map_cons, List.map_nil, xorList_cons, xorList_nil, hitHoriz]
    have h1 : decide (True ∧ r + 1 ≤ r) = false := decide_eq_false (by omega)
    have h2 : decide (True ∧ r ≤ r) = true := decide_eq_true ⟨trivial, Int.le_refl r⟩
    rw [h1, h2]; rfl
  have hc1 : chi [.vert r c, .horiz (r + 1) c, .vert r (c + 1), .horiz r c] (r + 1, c) = false := by
    simp only [chi, List.map_cons, List.map_nil, xorList_cons, xorList_nil, hitHoriz]
    have h1 : decide (True ∧ r + 1 ≤ r + 1) = true := decide_eq_true ⟨trivial, Int.le_refl _⟩
    have h2 : decide (True ∧ r ≤ r + 1) = true := decide_eq_true ⟨trivial, by omega⟩
    rw [h1, h2]; rfl
  have hc2 : chi [.vert r c, .horiz (r + 1) c, .vert r (c + 1), .horiz r c] (r + 1, c + 1) = false := by
    simp only [chi, List.map_cons, List.map_nil, xorList_cons, xorList_nil, hitHoriz]
    have h1 : decide (c = c + 1 ∧ r + 1 ≤ r + 1) = false := decide_eq_false (by omega)
    have h2 : decide (c = c + 1 ∧ r ≤ r + 1) = false := decide_eq_false (by omega)
    rw [h1, h2]; rfl
  have hc3 : chi [.vert r c, .horiz (r + 1) c, .vert r (c + 1), .horiz r c] (r, c + 1) = false := by
    simp only [chi, List.map_cons, List.map_nil, xorList_cons, xorList_nil, hitHoriz]
    have h1 : decide (c = c + 1 ∧ r + 1 ≤ r) = false := decide_eq_false (by omega)
    have h2 : decide (c = c + 1 ∧ r ≤ r) = false := decide_eq_false (by omega)
    rw [h1, h2]; rfl
  simp only [sq, List.map_cons, List.map_nil, xorList_cons, xorList_nil, hc0, hc1, hc2, hc3]
  rfl

/-! ## A3 Main Theorem: Boundary `chi` XOR of ANY Simple Grid Cycle = `(k - 1) % 2` -/

/-- Helper: `chi E p` when `E₁` and `E₂` have disjoint horizontal edge sets whose union is the horizontal edges of `E`. -/
theorem chi_eq_xor_of_horiz_disjoint {E E₁ E₂ : List GridEdge}
    (hE : E.Nodup) (h1 : E₁.Nodup) (h2 : E₂.Nodup)
    (hdisj : ∀ r c, ¬ (GridEdge.horiz r c ∈ E₁ ∧ GridEdge.horiz r c ∈ E₂))
    (hunion : ∀ r c, GridEdge.horiz r c ∈ E ↔ GridEdge.horiz r c ∈ E₁ ∨ GridEdge.horiz r c ∈ E₂)
    (p : Cell) :
    chi E p = xor (chi E₁ p) (chi E₂ p) := by
  let isH : GridEdge → Bool
    | .horiz _ _ => true
    | .vert _ _ => false
  have hfilt : ∀ (L : List GridEdge), chi L p = chi (L.filter isH) p := by
    intro L
    induction L with
    | nil => rfl
    | cons e t ih =>
      cases e with
      | horiz r c =>
        simp only [List.filter_cons, isH, ↓reduceIte, chi, List.map_cons, xorList_cons] at ih ⊢
        rw [ih]
      | vert r c =>
        simp only [List.filter_cons, isH, Bool.false_eq_true, ↓reduceIte, chi, List.map_cons, xorList_cons, hitHoriz, false_xor'] at ih ⊢
        exact ih
  rw [hfilt E, hfilt E₁, hfilt E₂, ← chi_append]
  apply chi_perm
  have hnd12 : (E₁.filter isH ++ E₂.filter isH).Nodup := by
    apply nodup_append_iff_kc.mpr
    refine ⟨h1.filter _, h2.filter _, ?_⟩
    intro e he1 he2
    cases e with
    | vert _ _ => simp [isH] at he1
    | horiz r c =>
      simp only [List.mem_filter, isH, and_true] at he1 he2
      exact hdisj r c ⟨he1, he2⟩
  apply perm_of_nodup_mem_iff_kc (hE.filter _) hnd12
  intro e
  cases e with
  | vert _ _ => simp [isH]
  | horiz r c => simp [isH, hunion r c]

/-- Helper: `cycleEdges` membership characterization for an edge `e`. -/
theorem mem_cycleEdges_iff {vs : List Cell} (e : GridEdge) :
    e ∈ cycleEdges vs ↔
      ∃ i : Fin vs.length,
        e = edgeOfCells vs[i.val] (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) := by
  unfold cycleEdges
  simp only [List.mem_map, mem_finRange_kc, true_and, eq_comm]

set_option maxHeartbeats 800000 in
/-- Helper: Strong induction on `n = vs.length` for A3. -/
private theorem simpleCycle_boundary_chi_aux :
    ∀ (N : Nat) (vs : List Cell), vs.length ≤ N → SimpleCycle vs →
      xorList (vs.map (chi (cycleEdges vs))) = decide ((vs.length / 2 - 1) % 2 = 1)
  | 0, vs, hle, hc => by have := hc.len_ge; omega
  | N + 1, vs, hle, hc => by
    obtain ⟨ws, r_max, c₁, d, hd1, hd3, hperm, hcW, hedgeW, hmaxW, hrun, hw0, hdrop⟩ :=
      hc.normalize_top_run
    have hlenW : ws.length = vs.length := hperm.length_eq
    have hevenW : ws.length % 2 = 0 := hcW.even_length
    have hred : xorList (vs.map (chi (cycleEdges vs))) = xorList (ws.map (chi (cycleEdges ws))) := by
      have h1 : xorList (vs.map (chi (cycleEdges vs))) = xorList (ws.map (chi (cycleEdges vs))) :=
        (xorList_perm (hperm.map _)).symm
      rw [h1]
      apply xorList_map_congr; intro x _
      exact (chi_perm hedgeW x).symm
    rw [hred, ← hlenW]
    by_cases hCaseA : ∃ j : Nat, 1 ≤ j ∧ j < d ∧ (r_max - 1, c₁ + (j : Int)) ∈ ws
    · obtain ⟨j, hj1, hjd, hq_mem⟩ := hCaseA
      obtain ⟨m, hm_lt, hqm⟩ := List.mem_iff_getElem.mp hq_mem
      have hm_gt : d + 2 < m := by
        apply Classical.byContradiction
        intro hle_m
        by_cases hm0 : m = 0
        · subst hm0; rw [hw0] at hqm; have := congrArg Prod.snd hqm; dsimp at this; omega
        · by_cases hmid : m ≤ d + 1
          · have hr := hrun (m - 1) (by omega)
            have heqm : (m - 1) + 1 = m := by omega
            simp only [heqm] at hr
            rw [hr] at hqm
            have := congrArg Prod.fst hqm; dsimp at this; omega
          · have hm2 : m = d + 2 := by omega
            subst hm2; rw [hdrop] at hqm
            have := congrArg Prod.snd hqm; dsimp at this; omega
      let u : Cell := ws[j + 1]'(by omega)
      let q : Cell := ws[m]'hm_lt
      have hu_eq : u = (r_max, c₁ + (j : Int)) := hrun j (by omega)
      have hq_eq : q = (r_max - 1, c₁ + (j : Int)) := hqm
      have hadj_uq : adjacent u q = true := by
        rw [hu_eq, hq_eq]; simp [adjacent, Cell.row, Cell.col]
      have hchord_vert : edgeOfCells u q = GridEdge.vert (r_max - 1) (c₁ + (j : Int)) := by
        rw [hu_eq, hq_eq]; unfold edgeOfCells
        have h1 : (r_max == r_max - 1) = false := by simp; omega
        have h2 : ¬ (r_max ≤ r_max - 1) := by omega
        simp [h1, h2]
      let vs₁ : List Cell := ws.take (j + 2) ++ ws.drop m
      let vs₂ : List Cell := (ws.drop (j + 1)).take (m - j)
      have hlen1 : vs₁.length = j + 2 + (ws.length - m) := by
        simp [vs₁, List.length_append, List.length_take, List.length_drop]; omega
      have hlen2 : vs₂.length = m - j := by
        simp [vs₂, List.length_take, List.length_drop]; omega
      have hget1 : ∀ i (hi : i < vs₁.length),
          vs₁[i] = if h : i < j + 2 then ws[i]'(by omega) else ws[m + (i - (j + 2))]'(by omega) := by
        intro i hi
        simp only [vs₁]
        have htl : (ws.take (j + 2)).length = j + 2 := by rw [List.length_take]; omega
        by_cases h : i < j + 2
        · rw [dif_pos h, List.getElem_append_left (by omega), List.getElem_take]
        · rw [dif_neg h, List.getElem_append_right (by omega), List.getElem_drop]
          congr 1; omega
      have hget2 : ∀ i (hi : i < vs₂.length),
          vs₂[i] = ws[j + 1 + i]'(by omega) := by
        intro i hi
        simp only [vs₂]
        rw [List.getElem_take, List.getElem_drop]
      have hnod1 : vs₁.Nodup := by
        have hsub : ws.Nodup := hcW.nodup
        have hsplit : ws = ws.take (j + 2) ++ ws.drop (j + 2) := (List.take_append_drop _ _).symm
        have hsplit2 : ws.drop (j + 2) = (ws.drop (j + 2)).take (m - (j + 2)) ++ ws.drop m := by
          have h := (List.take_append_drop (m - (j + 2)) (ws.drop (j + 2))).symm
          rw [List.drop_drop, show j + 2 + (m - (j + 2)) = m by omega] at h
          exact h
        rw [hsplit, hsplit2] at hsub
        have h1 := nodup_append_iff_kc.mp hsub
        have h2 := nodup_append_iff_kc.mp h1.2.1
        apply nodup_append_iff_kc.mpr
        exact ⟨h1.1, h2.2.1, fun x hx1 hx2 => h1.2.2 x hx1 (List.mem_append_right _ hx2)⟩
      have hnod2 : vs₂.Nodup := by
        have h1 : (ws.drop (j + 1)).Nodup := by
          have := hcW.nodup; rw [← List.take_append_drop (j + 1) ws] at this
          exact (nodup_append_iff_kc.mp this).2.1
        rw [← List.take_append_drop (m - j) (ws.drop (j + 1))] at h1
        exact (nodup_append_iff_kc.mp h1).1
      have hc1 : SimpleCycle vs₁ := by
        refine ⟨hnod1, by omega, ?_⟩
        intro i
        rw [hget1 i.val i.isLt, hget1 ((i.val + 1) % vs₁.length) (Nat.mod_lt _ (by omega))]
        by_cases hi1 : i.val < j + 1
        · have hmod : (i.val + 1) % vs₁.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          rw [dif_pos (by omega), dif_pos (by omega)]
          have hstep := hcW.step_adj ⟨i.val, by omega⟩
          have hmw : (i.val + 1) % ws.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [hmw] using hstep
        · by_cases hi2 : i.val = j + 1
          · have hmod : (i.val + 1) % vs₁.length = j + 2 := by rw [hi2]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hmod]
            simp only [hi2]
            rw [dif_pos (show j + 1 < j + 2 by omega), dif_neg (show ¬(j + 2 < j + 2) by omega)]
            simp only [Nat.sub_self, Nat.add_zero]
            exact hadj_uq
          · by_cases hi3 : i.val + 1 < vs₁.length
            · have hmod : (i.val + 1) % vs₁.length = i.val + 1 := Nat.mod_eq_of_lt hi3
              simp only [hmod]
              rw [dif_neg (by omega), dif_neg (by omega)]
              have hstep := hcW.step_adj ⟨m + (i.val - (j + 2)), by omega⟩
              have hmw : (m + (i.val - (j + 2)) + 1) % ws.length = m + (i.val + 1 - (j + 2)) := by
                rw [show m + (i.val - (j + 2)) + 1 = m + (i.val + 1 - (j + 2)) by omega]
                exact Nat.mod_eq_of_lt (by omega)
              simpa [hmw] using hstep
            · have hmod : (i.val + 1) % vs₁.length = 0 := by rw [show i.val + 1 = vs₁.length by omega, Nat.mod_self]
              simp only [hmod]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hidx : m + (i.val - (j + 2)) = ws.length - 1 := by omega
              simp only [hidx]
              have hstep := hcW.step_adj ⟨ws.length - 1, by omega⟩
              have hmw : (ws.length - 1 + 1) % ws.length = 0 := by rw [show ws.length - 1 + 1 = ws.length by omega, Nat.mod_self]
              simpa [hmw] using hstep
      have hc2 : SimpleCycle vs₂ := by
        refine ⟨hnod2, by omega, ?_⟩
        intro i
        rw [hget2 i.val i.isLt, hget2 ((i.val + 1) % vs₂.length) (Nat.mod_lt _ (by omega))]
        by_cases hi : i.val + 1 < vs₂.length
        · have hmod : (i.val + 1) % vs₂.length = i.val + 1 := Nat.mod_eq_of_lt hi
          simp only [hmod]
          have hstep := hcW.step_adj ⟨j + 1 + i.val, by omega⟩
          have hmw : (j + 1 + i.val + 1) % ws.length = j + 1 + (i.val + 1) := by
            rw [show j + 1 + i.val + 1 = j + 1 + (i.val + 1) by omega]
            exact Nat.mod_eq_of_lt (by omega)
          simpa [hmw] using hstep
        · have hmod : (i.val + 1) % vs₂.length = 0 := by rw [show i.val + 1 = vs₂.length by omega, Nat.mod_self]
          simp only [hmod, Nat.add_zero]
          have hm_eq : j + 1 + i.val = m := by omega
          simp only [hm_eq]
          rw [adjacent_comm]; exact hadj_uq
      have hedge_iff1 : ∀ r c, GridEdge.horiz r c ∈ cycleEdges vs₁ ↔
          ∃ (i : Nat) (hi : i < ws.length), (i < j + 1 ∨ m ≤ i) ∧
            GridEdge.horiz r c = edgeOfCells ws[i] (ws[(i + 1) % ws.length]'(Nat.mod_lt _ (by omega))) := by
        intro r c
        rw [mem_cycleEdges_iff]
        constructor
        · rintro ⟨i, hi_eq⟩
          rw [hget1 i.val i.isLt, hget1 ((i.val + 1) % vs₁.length) (Nat.mod_lt _ (by omega))] at hi_eq
          by_cases h1 : i.val < j + 1
          · have hmod : (i.val + 1) % vs₁.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod] at hi_eq
            rw [dif_pos (by omega), dif_pos (by omega)] at hi_eq
            refine ⟨i.val, by omega, Or.inl h1, ?_⟩
            have hmw : (i.val + 1) % ws.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            simpa [hmw] using hi_eq
          · by_cases h2 : i.val = j + 1
            · exfalso
              have hmod : (i.val + 1) % vs₁.length = j + 2 := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
              simp only [hmod] at hi_eq
              simp only [h2] at hi_eq
              rw [dif_pos (show j + 1 < j + 2 by omega), dif_neg (show ¬(j + 2 < j + 2) by omega)] at hi_eq
              simp only [Nat.sub_self, Nat.add_zero] at hi_eq
              change GridEdge.horiz r c = edgeOfCells u q at hi_eq
              rw [hchord_vert] at hi_eq; contradiction
            · by_cases h3 : i.val + 1 < vs₁.length
              · have hmod : (i.val + 1) % vs₁.length = i.val + 1 := Nat.mod_eq_of_lt h3
                simp only [hmod] at hi_eq
                rw [dif_neg (by omega), dif_neg (by omega)] at hi_eq
                refine ⟨m + (i.val - (j + 2)), by omega, Or.inr (by omega), ?_⟩
                have hmw : (m + (i.val - (j + 2)) + 1) % ws.length = m + (i.val + 1 - (j + 2)) := by
                  rw [show m + (i.val - (j + 2)) + 1 = m + (i.val + 1 - (j + 2)) by omega]
                  exact Nat.mod_eq_of_lt (by omega)
                simpa [hmw] using hi_eq
              · have hmod : (i.val + 1) % vs₁.length = 0 := by rw [show i.val + 1 = vs₁.length by omega, Nat.mod_self]
                simp only [hmod] at hi_eq
                rw [dif_neg (by omega), dif_pos (by omega)] at hi_eq
                have hidx : m + (i.val - (j + 2)) = ws.length - 1 := by omega
                simp only [hidx] at hi_eq
                refine ⟨ws.length - 1, by omega, Or.inr (by omega), ?_⟩
                have hmw : (ws.length - 1 + 1) % ws.length = 0 := by rw [show ws.length - 1 + 1 = ws.length by omega, Nat.mod_self]
                simpa [hmw] using hi_eq
        · rintro ⟨i, hi, hlt | hge, hi_eq⟩
          · refine ⟨⟨i, by omega⟩, ?_⟩
            rw [hget1 i (by omega), hget1 ((i + 1) % vs₁.length) (Nat.mod_lt _ (by omega))]
            have hmod : (i + 1) % vs₁.length = i + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod]
            rw [dif_pos (by omega), dif_pos (by omega)]
            have hmw : (i + 1) % ws.length = i + 1 := Nat.mod_eq_of_lt (by omega)
            simpa [hmw] using hi_eq
          · by_cases hlast : i + 1 < ws.length
            · refine ⟨⟨j + 2 + (i - m), by omega⟩, ?_⟩
              rw [hget1 _ (by omega), hget1 ((j + 2 + (i - m) + 1) % vs₁.length) (Nat.mod_lt _ (by omega))]
              have hmod : (j + 2 + (i - m) + 1) % vs₁.length = j + 2 + (i - m) + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [hmod]
              rw [dif_neg (by omega), dif_neg (by omega)]
              have h1 : m + (j + 2 + (i - m) - (j + 2)) = i := by omega
              have h2 : m + (j + 2 + (i - m) + 1 - (j + 2)) = i + 1 := by omega
              have hmw : (i + 1) % ws.length = i + 1 := Nat.mod_eq_of_lt hlast
              simp only [h1, h2]
              simp only [hmw] at hi_eq
              exact hi_eq
            · have hi_eq_n : i = ws.length - 1 := by omega
              refine ⟨⟨vs₁.length - 1, by omega⟩, ?_⟩
              rw [hget1 _ (by omega), hget1 ((vs₁.length - 1 + 1) % vs₁.length) (Nat.mod_lt _ (by omega))]
              have hmod : (vs₁.length - 1 + 1) % vs₁.length = 0 := by
                rw [show vs₁.length - 1 + 1 = vs₁.length by omega, Nat.mod_self]
              simp only [hmod]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have h1 : m + (vs₁.length - 1 - (j + 2)) = i := by omega
              have hmw : (i + 1) % ws.length = 0 := by rw [hi_eq_n, show ws.length - 1 + 1 = ws.length by omega, Nat.mod_self]
              simpa [h1, hmw] using hi_eq
      have hedge_iff2 : ∀ r c, GridEdge.horiz r c ∈ cycleEdges vs₂ ↔
          ∃ (i : Nat) (hi : i < ws.length), (j + 1 ≤ i ∧ i < m) ∧
            GridEdge.horiz r c = edgeOfCells ws[i] (ws[(i + 1) % ws.length]'(Nat.mod_lt _ (by omega))) := by
        intro r c
        rw [mem_cycleEdges_iff]
        constructor
        · rintro ⟨i, hi_eq⟩
          rw [hget2 i.val i.isLt, hget2 ((i.val + 1) % vs₂.length) (Nat.mod_lt _ (by omega))] at hi_eq
          by_cases h1 : i.val + 1 < vs₂.length
          · have hmod : (i.val + 1) % vs₂.length = i.val + 1 := Nat.mod_eq_of_lt h1
            simp only [hmod] at hi_eq
            refine ⟨j + 1 + i.val, by omega, ⟨by omega, by omega⟩, ?_⟩
            have hmw : (j + 1 + i.val + 1) % ws.length = j + 1 + (i.val + 1) := by
              rw [show j + 1 + i.val + 1 = j + 1 + (i.val + 1) by omega]; exact Nat.mod_eq_of_lt (by omega)
            simpa [hmw] using hi_eq
          · exfalso
            have hmod : (i.val + 1) % vs₂.length = 0 := by rw [show i.val + 1 = vs₂.length by omega, Nat.mod_self]
            simp only [hmod, Nat.add_zero] at hi_eq
            have hmeq : j + 1 + i.val = m := by omega
            simp only [hmeq] at hi_eq
            change GridEdge.horiz r c = edgeOfCells q u at hi_eq
            rw [edgeOfCells_comm (by rw [adjacent_comm]; exact hadj_uq), hchord_vert] at hi_eq
            contradiction
        · rintro ⟨i, hi, ⟨h1, h2⟩, hi_eq⟩
          refine ⟨⟨i - (j + 1), by omega⟩, ?_⟩
          rw [hget2 _ (by omega), hget2 ((i - (j + 1) + 1) % vs₂.length) (Nat.mod_lt _ (by omega))]
          have hmod : (i - (j + 1) + 1) % vs₂.length = i - (j + 1) + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          have ha : j + 1 + (i - (j + 1)) = i := by omega
          have hb : j + 1 + (i - (j + 1) + 1) = i + 1 := by omega
          have hmw : (i + 1) % ws.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [ha, hb, hmw] using hi_eq
      have hchi_split : ∀ p : Cell,
          chi (cycleEdges ws) p = xor (chi (cycleEdges vs₁) p) (chi (cycleEdges vs₂) p) := by
        intro p
        apply chi_eq_xor_of_horiz_disjoint hcW.edges_nodup hc1.edges_nodup hc2.edges_nodup
        · intro r c ⟨h1, h2⟩
          obtain ⟨i1, hi1, hc1', he1⟩ := (hedge_iff1 r c).mp h1
          obtain ⟨i2, hi2, hc2', he2⟩ := (hedge_iff2 r c).mp h2
          have heq_e := he1.symm.trans he2
          have hidx_eq : i1 = i2 := by
            have := (edgeOfCells_eq_iff (hcW.step_adj ⟨i1, hi1⟩) (hcW.step_adj ⟨i2, hi2⟩)).mp heq_e
            rcases this with ⟨h, _⟩ | ⟨h, h'⟩
            · exact getElem_inj_of_nodup hcW.nodup hi1 hi2 h
            · have hi1' := getElem_inj_of_nodup hcW.nodup hi1 _ h
              have hi2' := getElem_inj_of_nodup hcW.nodup _ hi2 h'
              have hmod1 : (i1 + 1) % ws.length = ((i2 + 1) % ws.length + 1) % ws.length := by rw [hi1']
              have hmod2 : ((i2 + 1) % ws.length + 1) % ws.length = (i2 + 2) % ws.length := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [hi2', hmod2] at hmod1
              by_cases h2lt : i2 + 2 < ws.length
              · rw [Nat.mod_eq_of_lt h2lt] at hmod1; omega
              · have hsub : (i2 + 2) % ws.length = i2 + 2 - ws.length := by
                  have h' : i2 + 2 = ws.length + (i2 + 2 - ws.length) := by omega
                  conv => lhs; rw [h']
                  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                rw [hsub] at hmod1; omega
          omega
        · intro r c
          rw [mem_cycleEdges_iff, hedge_iff1, hedge_iff2]
          constructor
          · rintro ⟨i, hi_eq⟩
            by_cases hlt : i.val < j + 1
            · exact Or.inl ⟨i.val, i.isLt, Or.inl hlt, hi_eq⟩
            · by_cases hlt2 : i.val < m
              · exact Or.inr ⟨i.val, i.isLt, ⟨by omega, hlt2⟩, hi_eq⟩
              · exact Or.inl ⟨i.val, i.isLt, Or.inr (by omega), hi_eq⟩
          · rintro (⟨i, hi, _, hi_eq⟩ | ⟨i, hi, _, hi_eq⟩)
            · exact ⟨⟨i, hi⟩, hi_eq⟩
            · exact ⟨⟨i, hi⟩, hi_eq⟩
      let P₁ : List Cell := ws.drop (m + 1) ++ ws.take (j + 1)
      let P₂ : List Cell := (ws.drop (j + 2)).take (m - j - 2)
      have hP1_len : P₁.length = (ws.length - (m + 1)) + (j + 1) := by
        simp [P₁, List.length_append, List.length_drop, List.length_take]; omega
      have hP2_len : P₂.length = m - j - 2 := by
        simp [P₂, List.length_take, List.length_drop]; omega
      have hP1_get : ∀ i (hi : i < P₁.length),
          P₁[i] = if h : i < ws.length - (m + 1) then ws[m + 1 + i]'(by omega) else ws[i - (ws.length - (m + 1))]'(by omega) := by
        intro i hi
        simp only [P₁]
        have hdl : (ws.drop (m + 1)).length = ws.length - (m + 1) := List.length_drop
        by_cases h : i < ws.length - (m + 1)
        · rw [dif_pos h, List.getElem_append_left (by omega), List.getElem_drop]
        · rw [dif_neg h, List.getElem_append_right (by omega), List.getElem_take]
          congr 1; omega
      have hP2_get : ∀ i (hi : i < P₂.length), P₂[i] = ws[j + 2 + i]'(by omega) := by
        intro i hi; simp only [P₂]; rw [List.getElem_take, List.getElem_drop]
      have hP1_disj : ∀ x ∈ P₁, x ∉ vs₂ := by
        intro x hx1 hx2
        obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hx1
        obtain ⟨i2, hi2, hEq⟩ := List.mem_iff_getElem.mp hx2
        rw [hP1_get i1 hi1] at hEq
        rw [hget2 i2 hi2] at hEq
        split at hEq
        · have := getElem_inj_of_nodup hcW.nodup (by omega) (by omega) hEq; omega
        · have := getElem_inj_of_nodup hcW.nodup (by omega) (by omega) hEq; omega
      have hP2_disj : ∀ x ∈ P₂, x ∉ vs₁ := by
        intro x hx2 hx1
        obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hx2
        obtain ⟨i1, hi1, hEq⟩ := List.mem_iff_getElem.mp hx1
        rw [hP2_get i2 hi2] at hEq
        rw [hget1 i1 hi1] at hEq
        split at hEq
        · have := getElem_inj_of_nodup hcW.nodup (by omega) (by omega) hEq; omega
        · have := getElem_inj_of_nodup hcW.nodup (by omega) (by omega) hEq; omega
      have hP1_chi2 : ∀ x ∈ P₁, chi (cycleEdges vs₂) x = false := by
        apply chi_eq_false_on_path_to_zero hc2.edges_nodup hc2.evenDeg
        · intro i hi
          rw [hP1_get i (by omega), hP1_get (i + 1) hi]
          by_cases h1 : i + 1 < ws.length - (m + 1)
          · rw [dif_pos (by omega), dif_pos h1]
            have hstep := hcW.step_adj ⟨m + 1 + i, by omega⟩
            have hmw : (m + 1 + i + 1) % ws.length = m + 1 + (i + 1) := by
              rw [show m + 1 + i + 1 = m + 1 + (i + 1) by omega]; exact Nat.mod_eq_of_lt (by omega)
            simpa [hmw] using hstep
          · by_cases h2 : i < ws.length - (m + 1)
            · rw [dif_pos h2, dif_neg h1]
              have he1 : m + 1 + i = ws.length - 1 := by omega
              have he2 : i + 1 - (ws.length - (m + 1)) = 0 := by omega
              simp only [he1, he2]
              have hstep := hcW.step_adj ⟨ws.length - 1, by omega⟩
              have hmw : (ws.length - 1 + 1) % ws.length = 0 := by rw [show ws.length - 1 + 1 = ws.length by omega, Nat.mod_self]
              simpa [hmw] using hstep
            · rw [dif_neg h2, dif_neg h1]
              have hstep := hcW.step_adj ⟨i - (ws.length - (m + 1)), by omega⟩
              have hmw : (i - (ws.length - (m + 1)) + 1) % ws.length = i + 1 - (ws.length - (m + 1)) := by
                rw [show i - (ws.length - (m + 1)) + 1 = i + 1 - (ws.length - (m + 1)) by omega]
                exact Nat.mod_eq_of_lt (by omega)
              simpa [hmw] using hstep
        · intro x hx; exact hc2.not_incident_of_not_mem (hP1_disj x hx)
        · have hz_mem : ws[j]'(by omega) ∈ P₁ := by
            have := List.getElem_mem (l := P₁) (n := (ws.length - (m + 1)) + j) (by omega)
            rw [hP1_get _ (by omega), dif_neg (by omega)] at this
            simpa [show ws.length - (m + 1) + j - (ws.length - (m + 1)) = j by omega] using this
          exact hz_mem
        · have hrow_z : ws[j]'(by omega) = (r_max, c₁ + ((j - 1 : Nat) : Int)) := by
            have := hrun (j - 1) (by omega)
            simpa [show j - 1 + 1 = j by omega] using this
          rw [hrow_z]
          exact chi_eq_false_above hc2.edges_nodup hc2.evenDeg
            (hc2.edgeMaxRow_le (fun p hp => by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
              rw [hget2 i hi]; exact hmaxW _ (List.getElem_mem _)))
            (Int.le_refl r_max) _
      have hP2_chi1 : ∀ x ∈ P₂, chi (cycleEdges vs₁) x = false := by
        apply chi_eq_false_on_path_to_zero hc1.edges_nodup hc1.evenDeg
        · intro i hi
          rw [hP2_get i (by omega), hP2_get (i + 1) hi]
          have hstep := hcW.step_adj ⟨j + 2 + i, by omega⟩
          have hmw : (j + 2 + i + 1) % ws.length = j + 2 + (i + 1) := by
            rw [show j + 2 + i + 1 = j + 2 + (i + 1) by omega]; exact Nat.mod_eq_of_lt (by omega)
          simpa [hmw] using hstep
        · intro x hx; exact hc1.not_incident_of_not_mem (hP2_disj x hx)
        · have hz_mem : ws[j + 2]'(by omega) ∈ P₂ := by
            have := List.getElem_mem (l := P₂) (n := 0) (by omega)
            rw [hP2_get 0 (by omega)] at this
            exact this
          exact hz_mem
        · have hrow_z : ws[j + 2]'(by omega) = (r_max, c₁ + ((j + 1 : Nat) : Int)) := hrun (j + 1) (by omega)
          rw [hrow_z]
          exact chi_eq_false_above hc1.edges_nodup hc1.evenDeg
            (hc1.edgeMaxRow_le (fun p hp => by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
              rw [hget1 i hi]
              split <;> exact hmaxW _ (List.getElem_mem _)))
            (Int.le_refl r_max) _
      have hperm_vs1 : vs₁.Perm (u :: q :: P₁) := by
        have htake : ws.take (j + 2) = ws.take (j + 1) ++ [u] := by
          exact List.take_succ_eq_append_getElem (l := ws) (i := j + 1) (by omega)
        have hdrop_m : ws.drop m = q :: ws.drop (m + 1) := List.drop_eq_getElem_cons hm_lt
        simp only [vs₁, P₁, htake, hdrop_m]
        have hp1 : (ws.take (j + 1) ++ [u]) ++ (q :: ws.drop (m + 1)) =
            ws.take (j + 1) ++ (u :: q :: ws.drop (m + 1)) := by simp
        rw [hp1]
        exact List.perm_append_comm
      have hperm_vs2 : vs₂.Perm (u :: q :: P₂) := by
        have hdrop1 : ws.drop (j + 1) = u :: ws.drop (j + 2) := List.drop_eq_getElem_cons (by omega)
        have htake1 : vs₂ = u :: (ws.drop (j + 2)).take (m - j - 1) := by
          have hsub : m - j = (m - j - 1) + 1 := by omega
          conv => lhs; unfold vs₂; rw [hdrop1, hsub, List.take_succ_cons]
        have htake2 : (ws.drop (j + 2)).take (m - j - 1) = P₂ ++ [q] := by
          have hsub : m - j - 1 = (m - j - 2) + 1 := by omega
          have hlen_d : m - j - 2 < (ws.drop (j + 2)).length := by rw [List.length_drop]; omega
          rw [hsub, List.take_succ_eq_append_getElem hlen_d]
          simp only [P₂, List.getElem_drop, q]
          have hidx : j + 2 + (m - j - 2) = m := by omega
          simp only [hidx]
        rw [htake1, htake2]
        exact List.Perm.cons u List.perm_append_comm
      have hperm_ws : ws.Perm (u :: q :: (P₁ ++ P₂)) := by
        have hs1 : ws = ws.take (j + 1) ++ ws.drop (j + 1) := (List.take_append_drop _ _).symm
        have hs2 : ws.drop (j + 1) = vs₂ ++ ws.drop (m + 1) := by
          have h := (List.take_append_drop (m - j) (ws.drop (j + 1))).symm
          rw [List.drop_drop, show j + 1 + (m - j) = m + 1 by omega] at h
          exact h
        rw [hs1, hs2]
        have hp1 : (ws.take (j + 1) ++ (vs₂ ++ ws.drop (m + 1))).Perm (vs₂ ++ P₁) := by
          have h := List.perm_append_comm (l₁ := ws.take (j + 1)) (l₂ := vs₂ ++ ws.drop (m + 1))
          simpa [P₁, List.append_assoc] using h
        have hp2 : (vs₂ ++ P₁).Perm (u :: q :: (P₂ ++ P₁)) := hperm_vs2.append_right P₁
        have hp3 : (u :: q :: (P₂ ++ P₁)).Perm (u :: q :: (P₁ ++ P₂)) :=
          List.Perm.cons u (List.Perm.cons q List.perm_append_comm)
        exact hp1.trans (hp2.trans hp3)
      have hih1 := simpleCycle_boundary_chi_aux N vs₁ (by omega) hc1
      have hih2 := simpleCycle_boundary_chi_aux N vs₂ (by omega) hc2
      rw [xorList_perm (hperm_ws.map _),
          xorList_map_congr (fun p _ => hchi_split p),
          xorList_map_xor]
      simp only [List.map_cons, List.map_append, xorList_cons, xorList_append]
      have hP2_z1 : xorList (P₂.map (chi (cycleEdges vs₁))) = false := by
        rw [xorList_map_congr hP2_chi1, xorList_map_const_false]
      have hP1_z2 : xorList (P₁.map (chi (cycleEdges vs₂))) = false := by
        rw [xorList_map_congr hP1_chi2, xorList_map_const_false]
      rw [hP2_z1, hP1_z2]
      have hv1_eq : xorList (vs₁.map (chi (cycleEdges vs₁))) =
          xor (chi (cycleEdges vs₁) u) (xor (chi (cycleEdges vs₁) q) (xorList (P₁.map (chi (cycleEdges vs₁))))) := by
        rw [xorList_perm (hperm_vs1.map _)]; rfl
      have hv2_eq : xorList (vs₂.map (chi (cycleEdges vs₂))) =
          xor (chi (cycleEdges vs₂) u) (xor (chi (cycleEdges vs₂) q) (xorList (P₂.map (chi (cycleEdges vs₂))))) := by
        rw [xorList_perm (hperm_vs2.map _)]; rfl
      rw [hv1_eq] at hih1
      rw [hv2_eq] at hih2
      simp only [xor_false', false_xor']
      rw [hih1, hih2]
      have hev1 := hc1.even_length
      have hev2 := hc2.even_length
      have hsum_len : vs₁.length + vs₂.length = ws.length + 2 := by omega
      have hhalf : vs₁.length / 2 + vs₂.length / 2 = ws.length / 2 + 1 := by omega
      have hge1 : 2 ≤ vs₁.length / 2 := by have := hc1.len_ge; omega
      have hge2 : 2 ≤ vs₂.length / 2 := by have := hc2.len_ge; omega
      have ha_mod : (vs₁.length / 2 - 1) % 2 = 0 ∨ (vs₁.length / 2 - 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have hb_mod : (vs₂.length / 2 - 1) % 2 = 0 ∨ (vs₂.length / 2 - 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases ha_mod with ha | ha <;> rcases hb_mod with hb | hb
      · have hc_m : (ws.length / 2 - 1) % 2 = 0 := by omega
        simp [ha, hb, hc_m]
      · have hc_m : (ws.length / 2 - 1) % 2 = 1 := by omega
        simp [ha, hb, hc_m]
      · have hc_m : (ws.length / 2 - 1) % 2 = 1 := by omega
        simp [ha, hb, hc_m]
      · have hc_m : (ws.length / 2 - 1) % 2 = 0 := by omega
        simp [ha, hb, hc_m]
    · have hnoU : ∀ j : Nat, 1 ≤ j → j < d → (r_max - 1, c₁ + (j : Int)) ∉ ws := by
        intro j hj1 hjd hm; exact hCaseA ⟨j, hj1, hjd, hm⟩
      by_cases hn4 : ws.length = 4
      · have hd_eq : d = 1 := by omega
        have hws_eq : ws = [(r_max - 1, c₁), (r_max, c₁), (r_max, c₁ + 1), (r_max - 1, c₁ + 1)] := by
          apply List.ext_getElem
          · simp [hn4]
          · intro i hi1 hi2
            have hi4 : i < 4 := by simpa using hi2
            match i with
            | 0 => simpa using hw0
            | 1 => simpa using hrun 0 (by omega)
            | 2 => simpa using hrun 1 (by omega)
            | 3 => simpa [hd_eq] using hdrop
        have hsq := unit_square_boundary_chi (r_max - 1) c₁
        have hr1 : r_max - 1 + 1 = r_max := by omega
        rw [hr1] at hsq
        rw [hws_eq, hsq]
        have hlen4 : ([(r_max - 1, c₁), (r_max, c₁), (r_max, c₁ + 1), (r_max - 1, c₁ + 1)] : List Cell).length = 4 := rfl
        rw [hlen4]; rfl
      · have hn6 : 6 ≤ ws.length := by have := hcW.len_ge; omega
        let U : List Cell := (List.range (d - 1)).map (fun (i : Nat) => (r_max - 1, c₁ + 1 + (i : Int)))
        let ws' : List Cell := (ws[0]'(by omega)) :: (U ++ ws.drop (d + 2))
        have hU_len : U.length = d - 1 := by simp [U]
        have hU_get : ∀ i (hi : i < U.length), U[i] = (r_max - 1, c₁ + 1 + (i : Int)) := by
          intro i hi; simp [U]
        have hlen' : ws'.length = ws.length - 2 := by
          simp [ws', List.length_append, hU_len, List.length_drop]; omega
        have hget' : ∀ i (hi : i < ws'.length),
            ws'[i] =
              if i = 0 then ws[0]'(by omega)
              else if h : i < d then (r_max - 1, c₁ + (i : Int))
              else ws[i + 2]'(by omega) := by
          intro i hi
          cases i with
          | zero => simp [ws']
          | succ i' =>
            simp only [ws', List.getElem_cons_succ]
            rw [if_neg (Nat.succ_ne_zero i')]
            by_cases hlt : i' + 1 < d
            · rw [dif_pos hlt, List.getElem_append_left (by omega), hU_get i' (by omega)]
              exact Prod.ext rfl (by omega)
            · rw [dif_neg hlt, List.getElem_append_right (by omega), List.getElem_drop]
              congr 1; omega
        have hU_nodup : U.Nodup := by
          apply nodup_map_of_injective (fun a b h => by
            have := congrArg Prod.snd h; dsimp at this; omega)
          exact List.nodup_range
        have hU_disj : ∀ x ∈ U, x ∉ ws := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          have hi_lt : i < d - 1 := List.mem_range.mp hi
          have h := hnoU (i + 1) (by omega) (by omega)
          have heq : (r_max - 1, c₁ + ((i + 1 : Nat) : Int)) = (r_max - 1, c₁ + 1 + (i : Int)) :=
            Prod.ext rfl (by omega)
          rwa [← heq]
        have hcommon_nodup : (ws[0]'(by omega) :: ws.drop (d + 2)).Nodup := by
          have hsub := hcW.nodup
          have hs : ws = ws[0]'(by omega) :: ((ws.drop 1).take (d + 1) ++ ws.drop (d + 2)) := by
            have h1 := List.drop_eq_getElem_cons (l := ws) (i := 0) (by omega)
            simp only [List.drop_zero] at h1
            have h2 := (List.take_append_drop (d + 1) (ws.drop 1)).symm
            rw [List.drop_drop, show 1 + (d + 1) = d + 2 by omega] at h2
            conv => lhs; rw [h1, h2]
          rw [hs] at hsub
          rcases List.nodup_cons.mp hsub with ⟨h0_not, htail⟩
          have hta := nodup_append_iff_kc.mp htail
          exact List.nodup_cons.mpr ⟨fun hm => h0_not (List.mem_append_right _ hm), hta.2.1⟩
        have hnod' : ws'.Nodup := by
          rcases List.nodup_cons.mp hcommon_nodup with ⟨h0_not, hdrop_nod⟩
          apply List.nodup_cons.mpr
          refine ⟨?_, ?_⟩
          · intro hm
            rcases List.mem_append.mp hm with hU | hD
            · exact hU_disj _ hU (List.getElem_mem _)
            · exact h0_not hD
          · apply nodup_append_iff_kc.mpr
            refine ⟨hU_nodup, hdrop_nod, fun x hxU hxD => hU_disj x hxU (List.mem_of_mem_drop hxD)⟩
        have hc' : SimpleCycle ws' := by
          refine ⟨hnod', by omega, ?_⟩
          intro i
          rw [hget' i.val i.isLt, hget' ((i.val + 1) % ws'.length) (Nat.mod_lt _ (by omega))]
          by_cases hi0 : i.val = 0
          · have hmod : (i.val + 1) % ws'.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hmod]
            rw [if_pos hi0, if_neg (by omega : (1 : Nat) ≠ 0)]
            by_cases hd2 : 1 < d
            · rw [dif_pos hd2, hw0]
              simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
              left; refine ⟨trivial, ?_⟩; omega
            · rw [dif_neg hd2, hw0]
              have hd1' : d = 1 := by omega
              have h3 : ws[1 + 2]'(by omega) = (r_max - 1, c₁ + 1) := by simpa [hd1'] using hdrop
              rw [h3]
              simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
              left; exact ⟨trivial, Or.inr trivial⟩
          · by_cases hid : i.val < d
            · have hmod : (i.val + 1) % ws'.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [hmod]
              rw [if_neg hi0, dif_pos hid, if_neg (by omega)]
              by_cases hid1 : i.val + 1 < d
              · rw [dif_pos hid1]
                simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
                left; refine ⟨trivial, ?_⟩; omega
              · rw [dif_neg hid1]
                have hdeq : i.val + 1 + 2 = d + 2 := by omega
                have hpt : ws[i.val + 1 + 2]'(by omega) = (r_max - 1, c₁ + (d : Int)) := by simpa [hdeq] using hdrop
                rw [hpt]
                simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
                left; refine ⟨trivial, ?_⟩; omega
            · by_cases hlast : i.val + 1 < ws'.length
              · have hmod : (i.val + 1) % ws'.length = i.val + 1 := Nat.mod_eq_of_lt hlast
                simp only [hmod]
                rw [if_neg hi0, dif_neg hid, if_neg (by omega), dif_neg (by omega)]
                have hstep := hcW.step_adj ⟨i.val + 2, by omega⟩
                have hmw : (i.val + 2 + 1) % ws.length = i.val + 1 + 2 := by
                  rw [show i.val + 2 + 1 = i.val + 1 + 2 by omega]; exact Nat.mod_eq_of_lt (by omega)
                simpa [hmw] using hstep
              · have hmod : (i.val + 1) % ws'.length = 0 := by rw [show i.val + 1 = ws'.length by omega, Nat.mod_self]
                simp only [hmod]
                rw [if_neg hi0, dif_neg hid]
                simp only [↓reduceIte]
                have hidx : i.val + 2 = ws.length - 1 := by omega
                simp only [hidx]
                have hstep := hcW.step_adj ⟨ws.length - 1, by omega⟩
                have hmw : (ws.length - 1 + 1) % ws.length = 0 := by rw [show ws.length - 1 + 1 = ws.length by omega, Nat.mod_self]
                simpa [hmw] using hstep
        let rectTop : List GridEdge := (List.range d).map (fun (i : Nat) => GridEdge.horiz r_max (c₁ + (i : Int)))
        let rectBot : List GridEdge := (List.range d).map (fun (i : Nat) => GridEdge.horiz (r_max - 1) (c₁ + (i : Int)))
        let commonEdges : List GridEdge :=
          (List.range (ws.length - (d + 2))).map (fun k =>
            if hk : d + 2 + k < ws.length then
              edgeOfCells ws[d + 2 + k] (ws[(d + 2 + k + 1) % ws.length]'(Nat.mod_lt _ (by omega)))
            else .vert 0 0)
        have hchi_diff : ∀ p : Cell,
            xor (chi (cycleEdges ws) p) (chi (cycleEdges ws') p) =
              decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + (d : Int)) := by
          intro p
          have hws_split : chi (cycleEdges ws) p = xor (chi rectTop p) (chi commonEdges p) := by
            have h_all : (cycleEdges ws).Perm
                (GridEdge.vert (r_max - 1) c₁ :: GridEdge.vert (r_max - 1) (c₁ + (d : Int)) :: (rectTop ++ commonEdges)) := by
              have hfin : cycleEdges ws =
                  (List.range ws.length).map (fun k =>
                    if hk : k < ws.length then
                      edgeOfCells ws[k] (ws[(k + 1) % ws.length]'(Nat.mod_lt _ (by omega)))
                    else .vert 0 0) := by
                unfold cycleEdges
                apply List.ext_getElem
                · simp
                · intro i h1 h2
                  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.cast]
                  have hi : i < ws.length := by simp at h2; exact h2
                  rw [dif_pos hi]
              rw [hfin]
              have hr_split : List.range ws.length =
                  [0] ++ ((List.range d).map (fun i => i + 1)) ++ [d + 1] ++ ((List.range (ws.length - (d + 2))).map (fun k => d + 2 + k)) := by
                apply List.ext_getElem
                · simp; omega
                · intro i h1 h2
                  simp only [List.getElem_range, List.append_assoc]
                  by_cases h0 : i = 0
                  · subst h0; simp
                  · by_cases h1' : i < d + 1
                    · rw [List.getElem_append_right (by simp; omega)]
                      simp only [List.length_singleton]
                      rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
                      omega
                    · by_cases h2' : i = d + 1
                      · subst h2'
                        rw [List.getElem_append_right (by simp)]
                        simp only [List.length_singleton]
                        rw [List.getElem_append_right (by simp)]
                        simp only [List.length_map, List.length_range]
                        rw [List.getElem_append_left (by simp)]
                        simp
                      · rw [List.getElem_append_right (by simp; omega)]
                        simp only [List.length_singleton]
                        rw [List.getElem_append_right (by simp; omega)]
                        simp only [List.length_map, List.length_range]
                        rw [List.getElem_append_right (by simp; omega)]
                        simp only [List.length_singleton, List.getElem_map, List.getElem_range]
                        omega
              rw [hr_split, List.map_append, List.map_append, List.map_append]
              have hp0 : ([0].map (fun k => if hk : k < ws.length then edgeOfCells ws[k] (ws[(k + 1) % ws.length]'(Nat.mod_lt _ (by omega))) else .vert 0 0)) =
                  [GridEdge.vert (r_max - 1) c₁] := by
                simp only [List.map_cons, List.map_nil, dif_pos (by omega : 0 < ws.length)]
                congr 1
                have hm : (0 + 1) % ws.length = 1 := Nat.mod_eq_of_lt (by omega)
                simp only [hm, hw0, show ws[1]'(by omega) = (r_max, c₁) by simpa using hrun 0 (by omega)]
                unfold edgeOfCells
                have h1 : (r_max - 1 == r_max) = false := by simp; omega
                have h2 : r_max - 1 ≤ r_max := by omega
                simp [h1, h2]
              have hp1 : (((List.range d).map (fun i => i + 1)).map (fun k =>
                    if hk : k < ws.length then edgeOfCells ws[k] (ws[(k + 1) % ws.length]'(Nat.mod_lt _ (by omega))) else .vert 0 0)) = rectTop := by
                rw [List.map_map]; unfold rectTop
                apply List.ext_getElem
                · simp
                · intro i h1 h2
                  have hi : i < d := by simp at h2; exact h2
                  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, dif_pos (by omega : i + 1 < ws.length)]
                  have hm : (i + 1 + 1) % ws.length = i + 2 := Nat.mod_eq_of_lt (by omega)
                  simp only [hm, hrun i (by omega), show ws[i + 2]'(by omega) = (r_max, c₁ + ((i + 1 : Nat) : Int)) by exact hrun (i + 1) (by omega)]
                  unfold edgeOfCells
                  have hle : c₁ + (i : Int) ≤ c₁ + ((i + 1 : Nat) : Int) := by omega
                  simp [hle]; omega
              have hp2 : ([d + 1].map (fun k => if hk : k < ws.length then edgeOfCells ws[k] (ws[(k + 1) % ws.length]'(Nat.mod_lt _ (by omega))) else .vert 0 0)) =
                  [GridEdge.vert (r_max - 1) (c₁ + (d : Int))] := by
                simp only [List.map_cons, List.map_nil, dif_pos (by omega : d + 1 < ws.length)]
                congr 1
                have hm : (d + 1 + 1) % ws.length = d + 2 := Nat.mod_eq_of_lt (by omega)
                simp only [hm, hrun d (Nat.le_refl d), hdrop]
                unfold edgeOfCells
                have h1 : (r_max == r_max - 1) = false := by simp; omega
                have h2 : ¬ (r_max ≤ r_max - 1) := by omega
                simp [h1, h2]
              have hp3 : (((List.range (ws.length - (d + 2))).map (fun k => d + 2 + k)).map (fun k =>
                    if hk : k < ws.length then edgeOfCells ws[k] (ws[(k + 1) % ws.length]'(Nat.mod_lt _ (by omega))) else .vert 0 0)) = commonEdges := by
                rw [List.map_map]; rfl
              rw [hp0, hp1, hp2, hp3]
              simp only [List.append_assoc, List.singleton_append, List.cons_append]
              apply List.Perm.cons
              have hpa : (rectTop ++ (GridEdge.vert (r_max - 1) (c₁ + ↑d) :: commonEdges)).Perm
                  ((GridEdge.vert (r_max - 1) (c₁ + ↑d) :: commonEdges) ++ rectTop) := List.perm_append_comm
              exact hpa.trans (List.Perm.cons _ List.perm_append_comm)
            rw [chi_perm h_all p]
            simp only [chi, List.map_cons, List.map_append, xorList_cons, xorList_append, hitHoriz, false_xor']
          have hws'_eq : cycleEdges ws' = rectBot ++ commonEdges := by
            apply List.ext_getElem
            · simp [cycleEdges, rectBot, commonEdges, hlen']; omega
            · intro i h1 h2
              have hi : i < ws'.length := by simpa [cycleEdges] using h1
              simp only [cycleEdges, List.getElem_map, List.getElem_finRange, Fin.cast]
              dsimp only
              rw [hget' i hi, hget' ((i + 1) % ws'.length) (Nat.mod_lt _ (by omega))]
              by_cases hid : i < d
              · rw [List.getElem_append_left (by simp [rectBot]; omega)]
                simp only [rectBot, List.getElem_map, List.getElem_range]
                have hmod : (i + 1) % ws'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
                have hleft : (if i = 0 then ws[0]'(by omega) else if h : i < d then (r_max - 1, c₁ + (i : Int)) else ws[i + 2]'(by omega)) =
                    (r_max - 1, c₁ + (i : Int)) := by
                  by_cases hi0 : i = 0
                  · subst hi0; simpa using hw0
                  · rw [if_neg hi0, dif_pos hid]
                have hright : (if (i + 1) % ws'.length = 0 then ws[0]'(by omega)
                    else if h : (i + 1) % ws'.length < d then (r_max - 1, c₁ + (((i + 1) % ws'.length : Nat) : Int))
                    else ws[(i + 1) % ws'.length + 2]'(by omega)) = (r_max - 1, c₁ + ((i + 1 : Nat) : Int)) := by
                  simp only [hmod]
                  rw [if_neg (Nat.succ_ne_zero i)]
                  by_cases hlt : i + 1 < d
                  · rw [dif_pos hlt]
                  · rw [dif_neg hlt]
                    have heq : i + 1 + 2 = d + 2 := by omega
                    have : i + 1 = d := by omega
                    simpa [heq, this] using hdrop
                rw [hleft, hright]
                unfold edgeOfCells
                have hle : c₁ + (i : Int) ≤ c₁ + ((i + 1 : Nat) : Int) := by omega
                simp [hle]; omega
              · rw [List.getElem_append_right (by simp [rectBot]; omega)]
                simp only [rectBot, List.length_map, List.length_range, commonEdges, List.getElem_map, List.getElem_range]
                rw [dif_pos (by omega : d + 2 + (i - d) < ws.length)]
                rw [if_neg (by omega), dif_neg hid]
                have hleft_idx : i + 2 = d + 2 + (i - d) := by omega
                by_cases hlast : i + 1 < ws'.length
                · have hmod : (i + 1) % ws'.length = i + 1 := Nat.mod_eq_of_lt hlast
                  simp only [hmod]
                  rw [if_neg (Nat.succ_ne_zero i), dif_neg (by omega)]
                  have hmw : (d + 2 + (i - d) + 1) % ws.length = i + 1 + 2 := by
                    rw [show d + 2 + (i - d) + 1 = i + 1 + 2 by omega]; exact Nat.mod_eq_of_lt (by omega)
                  simp only [hleft_idx, hmw]
                · have hmod : (i + 1) % ws'.length = 0 := by rw [show i + 1 = ws'.length by omega, Nat.mod_self]
                  simp only [hmod]
                  simp only [↓reduceIte]
                  have hmw : (d + 2 + (i - d) + 1) % ws.length = 0 := by
                    rw [show d + 2 + (i - d) + 1 = ws.length by omega, Nat.mod_self]
                  simp only [hleft_idx, hmw]
          rw [hws_split, hws'_eq, chi_append]
          have hcancel : xor (xor (chi rectTop p) (chi commonEdges p)) (xor (chi rectBot p) (chi commonEdges p)) =
              xor (chi rectTop p) (chi rectBot p) := by
            cases chi rectTop p <;> cases chi commonEdges p <;> cases chi rectBot p <;> rfl
          rw [hcancel]
          unfold chi rectTop rectBot
          rw [List.map_map, List.map_map, ← xorList_map_xor]
          have hrange_xor : ∀ k : Nat,
              xorList ((List.range k).map (fun (i : Nat) =>
                xor (hitHoriz p (.horiz r_max (c₁ + (i : Int))))
                    (hitHoriz p (.horiz (r_max - 1) (c₁ + (i : Int)))))) =
              decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + (k : Int)) := by
            intro k
            induction k with
            | zero =>
              simp only [List.range_zero, List.map_nil, xorList_nil, Int.ofNat_zero, Int.add_zero]
              symm; apply decide_eq_false; omega
            | succ k ih =>
              rw [List.range_succ, List.map_append, xorList_append, ih]
              simp only [List.map_cons, List.map_nil, xorList_cons, xorList_nil, xor_false', hitHoriz]
              by_cases hp1 : p.1 = r_max - 1
              · by_cases hlt : c₁ ≤ p.2 ∧ p.2 < c₁ + (k : Int)
                · have h1 : decide (c₁ + (k : Int) = p.2 ∧ r_max ≤ p.1) = false := decide_eq_false (by omega)
                  have h2 : decide (c₁ + (k : Int) = p.2 ∧ r_max - 1 ≤ p.1) = false := decide_eq_false (by omega)
                  have h3 : decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + ((k + 1 : Nat) : Int)) = true :=
                    decide_eq_true ⟨hp1, hlt.1, by omega⟩
                  have h4 : decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + (k : Int)) = true :=
                    decide_eq_true ⟨hp1, hlt⟩
                  rw [h1, h2, h3, h4]; rfl
                · by_cases heq : p.2 = c₁ + (k : Int)
                  · have h1 : decide (c₁ + (k : Int) = p.2 ∧ r_max ≤ p.1) = false := decide_eq_false (by omega)
                    have h2 : decide (c₁ + (k : Int) = p.2 ∧ r_max - 1 ≤ p.1) = true := decide_eq_true ⟨heq.symm, by omega⟩
                    have h3 : decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + ((k + 1 : Nat) : Int)) = true :=
                      decide_eq_true ⟨hp1, by omega, by omega⟩
                    have h4 : decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + (k : Int)) = false := decide_eq_false (by omega)
                    rw [h1, h2, h3, h4]; rfl
                  · have h1 : decide (c₁ + (k : Int) = p.2 ∧ r_max ≤ p.1) = false := decide_eq_false (by omega)
                    have h2 : decide (c₁ + (k : Int) = p.2 ∧ r_max - 1 ≤ p.1) = false := decide_eq_false (by omega)
                    have h3 : decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + ((k + 1 : Nat) : Int)) = false := decide_eq_false (by omega)
                    have h4 : decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + (k : Int)) = false := decide_eq_false (by omega)
                    rw [h1, h2, h3, h4]; rfl
              · have hsame : decide (c₁ + (k : Int) = p.2 ∧ r_max ≤ p.1) =
                    decide (c₁ + (k : Int) = p.2 ∧ r_max - 1 ≤ p.1) := by
                  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
                have h3 : decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + ((k + 1 : Nat) : Int)) = false := decide_eq_false (by omega)
                have h4 : decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + (k : Int)) = false := decide_eq_false (by omega)
                rw [hsame, h3, h4, xor_self']; rfl
          exact hrange_xor d
        let top : List Cell := (ws.drop 1).take (d + 1)
        let common : List Cell := (ws[0]'(by omega)) :: ws.drop (d + 2)
        have hperm_ws_B : ws.Perm (top ++ common) := by
          have hs : ws = (ws[0]'(by omega)) :: (top ++ ws.drop (d + 2)) := by
            have h1 := List.drop_eq_getElem_cons (l := ws) (i := 0) (by omega)
            simp only [List.drop_zero] at h1
            have h2 := (List.take_append_drop (d + 1) (ws.drop 1)).symm
            rw [List.drop_drop, show 1 + (d + 1) = d + 2 by omega] at h2
            conv => lhs; rw [h1, h2]
          rw [hs]
          have hp1 := (List.perm_append_comm (l₁ := [ws[0]'(by omega)]) (l₂ := top)).append_right (ws.drop (d + 2))
          simpa [common, List.append_assoc] using hp1
        have hperm_ws'_B : ws'.Perm (U ++ common) := by
          simp only [ws', common]
          have := (List.perm_append_comm (l₁ := [ws[0]'(by omega)]) (l₂ := U)).append_right (ws.drop (d + 2))
          simpa [List.append_assoc] using this
        have htop_zero : ∀ p ∈ top, chi (cycleEdges ws) p = false := by
          intro p hp
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
          have hi_lt : i < d + 1 := by simp [top, List.length_take, List.length_drop] at hi; omega
          have hpt : top[i] = (r_max, c₁ + (i : Int)) := by
            simp only [top, List.getElem_take, List.getElem_drop]
            simpa [Nat.add_comm] using hrun i (by omega)
          rw [hpt]
          exact chi_eq_false_above hcW.edges_nodup hcW.evenDeg (hcW.edgeMaxRow_le hmaxW) (Int.le_refl r_max) _
        have hU_zero : ∀ p ∈ U, chi (cycleEdges ws') p = false := by
          intro p hp
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
          have hi_lt : i < d - 1 := List.mem_range.mp hi
          have hnot_top : (r_max, c₁ + 1 + (i : Int)) ∉ ws' := by
            intro hm
            obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hm
            rw [hget' idx hidx] at hEq
            by_cases h0 : idx = 0
            · rw [if_pos h0, hw0] at hEq; have := congrArg Prod.fst hEq; dsimp at this; omega
            · rw [if_neg h0] at hEq
              by_cases h1 : idx < d
              · rw [dif_pos h1] at hEq; have := congrArg Prod.fst hEq; dsimp at this; omega
              · rw [dif_neg h1] at hEq
                have hrun_pt : ws[i + 2]'(by omega) = (r_max, c₁ + 1 + (i : Int)) := by
                  have := hrun (i + 1) (by omega)
                  rw [this]; exact Prod.ext rfl (by omega)
                rw [← hrun_pt] at hEq
                have := getElem_inj_of_nodup hcW.nodup (by omega) (by omega) hEq
                omega
          have hnot_edge : GridEdge.horiz r_max (c₁ + 1 + (i : Int)) ∉ cycleEdges ws' := by
            intro he
            exact hnot_top ((hc'.mem_iff_incident_edge _).mpr ⟨_, he, by simp [GridEdge.incident]⟩)
          have hj := chi_vertical_jump hc'.edges_nodup (r_max - 1) (c₁ + 1 + (i : Int))
          have hr1 : r_max - 1 + 1 = r_max := by omega
          rw [hr1] at hj
          have habove : chi (cycleEdges ws') (r_max, c₁ + 1 + (i : Int)) = false := by
            apply chi_eq_false_above hc'.edges_nodup hc'.evenDeg _ (Int.le_refl r_max) _
            apply hc'.edgeMaxRow_le
            intro q hq
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
            rw [hget' idx hidx]
            by_cases h0 : idx = 0
            · rw [if_pos h0, hw0]; dsimp; omega
            · rw [if_neg h0]
              by_cases h1 : idx < d
              · rw [dif_pos h1]; dsimp; omega
              · rw [dif_neg h1]; exact hmaxW _ (List.getElem_mem _)
          rw [habove, false_xor'] at hj
          simp only [hnot_edge, decide_false] at hj
          exact hj
        have hdrop_R_false : ∀ p ∈ ws.drop (d + 2),
            decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + (d : Int)) = false := by
          intro p hp
          apply decide_eq_false
          rintro ⟨hr, hc_ge, hc_lt⟩
          by_cases heq : p.2 = c₁
          · have hp0 : p = ws[0]'(by omega) := by rw [hw0]; exact Prod.ext hr heq
            rcases List.nodup_cons.mp hcommon_nodup with ⟨h0_not, _⟩
            exact h0_not (hp0 ▸ hp)
          · let j := (p.2 - c₁).toNat
            have hj1 : 1 ≤ j := by omega
            have hjd : j < d := by omega
            have hp_eq : p = (r_max - 1, c₁ + (j : Int)) := Prod.ext hr (by omega)
            exact hnoU j hj1 hjd (hp_eq ▸ List.mem_of_mem_drop hp)
        have hcommon_xor : xorList (common.map (chi (cycleEdges ws))) =
            xor (xorList (common.map (chi (cycleEdges ws')))) true := by
          have hpt : ∀ p ∈ common,
              chi (cycleEdges ws) p =
                xor (chi (cycleEdges ws') p) (decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + (d : Int))) := by
            intro p _
            have h := hchi_diff p
            generalize chi (cycleEdges ws) p = a at h ⊢
            generalize chi (cycleEdges ws') p = b at h ⊢
            generalize decide (p.1 = r_max - 1 ∧ c₁ ≤ p.2 ∧ p.2 < c₁ + (d : Int)) = c at h ⊢
            cases a <;> cases b <;> cases c <;> simp_all
          rw [xorList_map_congr hpt, xorList_map_xor]
          congr 1
          simp only [common, List.map_cons, xorList_cons, hw0]
          have h0_true : decide (True ∧ c₁ ≤ c₁ ∧ c₁ < c₁ + (d : Int)) = true :=
            decide_eq_true ⟨trivial, Int.le_refl _, by omega⟩
          rw [h0_true, xorList_map_congr hdrop_R_false, xorList_map_const_false]
          rfl
        have hih' := simpleCycle_boundary_chi_aux N ws' (by omega) hc'
        have htop_z : xorList (top.map (chi (cycleEdges ws))) = false := by
          rw [xorList_map_congr htop_zero, xorList_map_const_false]
        have hU_z : xorList (U.map (chi (cycleEdges ws'))) = false := by
          rw [xorList_map_congr hU_zero, xorList_map_const_false]
        have hlhs : xorList (ws.map (chi (cycleEdges ws))) = xorList (common.map (chi (cycleEdges ws))) := by
          rw [xorList_perm (hperm_ws_B.map _), List.map_append, xorList_append, htop_z, false_xor']
        have hrhs : xorList (ws'.map (chi (cycleEdges ws'))) = xorList (common.map (chi (cycleEdges ws'))) := by
          rw [xorList_perm (hperm_ws'_B.map _), List.map_append, xorList_append, hU_z, false_xor']
        rw [hlhs, hcommon_xor, ← hrhs, hih', hlen']
        have hmod : ((ws.length - 2) / 2 - 1) % 2 = 0 ∨ ((ws.length - 2) / 2 - 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        rcases hmod with hm | hm
        · have hm2 : (ws.length / 2 - 1) % 2 = 1 := by omega
          simp [hm, hm2]
        · have hm2 : (ws.length / 2 - 1) % 2 = 0 := by omega
          simp [hm, hm2]

theorem simpleCycle_boundary_chi {vs : List Cell} (hc : SimpleCycle vs) :
    xorList (vs.map (chi (cycleEdges vs))) = decide ((vs.length / 2 - 1) % 2 = 1) :=
  simpleCycle_boundary_chi_aux vs.length vs (Nat.le_refl _) hc

theorem kasteleyn_cycle_parity {V : List Cell} (hV : V.Nodup)
    {vs : List Cell} (hc : SimpleCycle vs)
    {restM : Tiling}
    (hvalid : ∀ d ∈ restM, adjacent d.1 d.2 = true)
    (hcovers : (vs ++ tilingCells restM).Perm V) :
    xorList ((cycleEdges vs).map (kasteleynBit V)) = decide ((vs.length / 2 - 1) % 2 = 1) := by
  rw [kasteleyn_fubini V (cycleEdges vs)]
  rw [← xorList_perm (hcovers.map _), List.map_append, xorList_append]
  have hnod_all : (vs ++ tilingCells restM).Nodup := hcovers.nodup_iff.mpr hV
  have hdisj := (nodup_append_iff_kc.mp hnod_all).2.2
  have hrest_zero : xorList ((tilingCells restM).map (chi (cycleEdges vs))) = false := by
    have hdisj' : ∀ d ∈ restM, d.1 ∉ vs ∧ d.2 ∉ vs := by
      intro d hd
      have h1 : d.1 ∈ tilingCells restM := mem_tilingCells hd (by simp [dominoCells])
      have h2 : d.2 ∈ tilingCells restM := mem_tilingCells hd (by simp [dominoCells])
      exact ⟨fun hm => hdisj d.1 hm h1, fun hm => hdisj d.2 hm h2⟩
    clear hcovers hnod_all hdisj hV
    induction restM with
    | nil => rfl
    | cons d ds ih =>
      simp only [tilingCells_cons, List.map_cons, xorList_cons]
      have hd_adj := hvalid d (by simp)
      have ⟨h1_not, h2_not⟩ := hdisj' d (by simp)
      have heq := chi_eq_of_adjacent_not_incident hc.edges_nodup hc.evenDeg hd_adj
        (hc.not_incident_of_not_mem h1_not) (hc.not_incident_of_not_mem h2_not)
      have htail := ih (fun e he => hvalid e (List.mem_cons_of_mem d he))
        (fun e he => hdisj' e (List.mem_cons_of_mem d he))
      rw [heq, htail, xor_false', xor_self']
  rw [hrest_zero, xor_false', simpleCycle_boundary_chi hc]

end Domino32
