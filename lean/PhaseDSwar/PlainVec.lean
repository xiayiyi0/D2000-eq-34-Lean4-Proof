import PhaseDSwar.BrokenDP

namespace PhaseDSwar

/-! # Zero-SWAR Plain-`Nat` Binary-Tree Vectors (`Vec`) with Exact Soundness -/

inductive Vec where
  | z
  | leaf (v : Nat)
  | node (l r : Vec)
  deriving DecidableEq

def Vec.WF : Vec → Nat → Prop
  | .z, _ => True
  | .leaf _, 0 => True
  | .node l r, d + 1 => l.WF d ∧ r.WF d
  | _, _ => False

def Vec.checkWF : Vec → Nat → Bool
  | .z, _ => true
  | .leaf _, 0 => true
  | .node l r, d + 1 => l.checkWF d && r.checkWF d
  | _, _ => false

theorem Vec.checkWF_sound : ∀ (v : Vec) (d : Nat), v.checkWF d = true → v.WF d
  | .z, _, _ => trivial
  | .leaf _, 0, _ => trivial
  | .node l r, d + 1, h => by
    simp only [Vec.checkWF, Bool.and_eq_true] at h
    exact ⟨Vec.checkWF_sound l d h.1, Vec.checkWF_sound r d h.2⟩
  | .node _ _, 0, h => by simp [Vec.checkWF] at h
  | .leaf _, _ + 1, h => by simp [Vec.checkWF] at h

def Vec.eval : Vec → Nat → Nat → Nat
  | .z, _, _ => 0
  | .leaf x, 0, _ => x
  | .node l r, d + 1, m => if bit m d then r.eval d m else l.eval d m
  | _, _, _ => 0

theorem lt_pow2_of_bit_false {d m : Nat} (hm : m < 2 ^ (d + 1)) (h : bit m d = false) :
    m < 2 ^ d := by
  rw [bit_eq_false_iff] at h
  rw [Nat.pow_succ] at hm
  have hq : m / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul (pow2_pos d)).mpr (by rw [Nat.mul_comm]; exact hm)
  have hq0 : m / 2 ^ d = 0 := by
    cases hval : m / 2 ^ d with
    | zero => rfl
    | succ k => rw [hval] at h hq; omega
  have hdecomp := Nat.div_add_mod m (2 ^ d)
  rw [hq0, Nat.mul_zero, Nat.zero_add] at hdecomp
  have hmod := Nat.mod_lt m (pow2_pos d)
  omega

theorem Vec.eval_bit_congr : ∀ {d : Nat} {v : Vec} {m1 m2 : Nat},
    v.WF d → (∀ i < d, bit m1 i = bit m2 i) → v.eval d m1 = v.eval d m2
  | _, .z, _, _, _, _ => rfl
  | 0, .leaf _, _, _, _, _ => rfl
  | d + 1, .node l r, m1, m2, ⟨hl, hr⟩, hbits => by
    simp only [Vec.eval, hbits d (by omega)]
    split
    · exact Vec.eval_bit_congr hr (fun i hi => hbits i (by omega))
    · exact Vec.eval_bit_congr hl (fun i hi => hbits i (by omega))
  | 0, .node _ _, _, _, hwf, _ => hwf.elim
  | _ + 1, .leaf _, _, _, hwf, _ => hwf.elim

def Vec.split : Vec → Vec × Vec
  | .node l r => (l, r)
  | _ => (.z, .z)

theorem Vec.split_spec {d : Nat} {v : Vec} (hwf : v.WF (d + 1)) :
    (v.split).1.WF d ∧ (v.split).2.WF d ∧
    ∀ m, v.eval (d + 1) m = if bit m d then (v.split).2.eval d m else (v.split).1.eval d m := by
  cases v with
  | z => exact ⟨trivial, trivial, fun m => by simp [Vec.split, Vec.eval]⟩
  | leaf _ => exact hwf.elim
  | node l r => exact ⟨hwf.1, hwf.2, fun _ => rfl⟩

def Vec.e0 : Nat → Vec
  | 0 => .leaf 1
  | d + 1 => .node (Vec.e0 d) .z

theorem Vec.e0_spec : ∀ d : Nat, (Vec.e0 d).WF d ∧ ∀ m < 2 ^ d, (Vec.e0 d).eval d m = e0Vec m
  | 0 => ⟨trivial, fun m hm => by
      have : m = 0 := by omega
      subst this; rfl⟩
  | d + 1 => by
    have ⟨hwf, hev⟩ := Vec.e0_spec d
    refine ⟨⟨hwf, trivial⟩, fun m hm => ?_⟩
    simp only [Vec.e0, Vec.eval]
    by_cases hbd : bit m d = true
    · rw [if_pos hbd]
      have hge := pow2_le_of_bit hbd
      have hpos := pow2_pos d
      have hne : m ≠ 0 := by omega
      simp [e0Vec, hne]
    · have hbf : bit m d = false := Bool.eq_false_iff.mpr hbd
      rw [if_neg hbd]
      exact hev m (lt_pow2_of_bit_false hm hbf)

def Vec.add : Vec → Vec → Vec
  | .z, v => v
  | v, .z => v
  | .leaf x, .leaf y => .leaf (x + y)
  | .node l1 r1, .node l2 r2 => .node (l1.add l2) (r1.add r2)
  | _, _ => .z

theorem Vec.add_spec : ∀ {d : Nat} {v1 v2 : Vec}, v1.WF d → v2.WF d →
    (v1.add v2).WF d ∧ ∀ m, (v1.add v2).eval d m = v1.eval d m + v2.eval d m
  | _, .z, v2, _, h2 => by
    simp only [Vec.add]
    exact ⟨h2, fun m => by simp [Vec.eval]⟩
  | _, .leaf x, .z, h1, _ => ⟨h1, fun m => by simp [Vec.add, Vec.eval]⟩
  | _, .node l1 r1, .z, h1, _ => ⟨h1, fun m => by simp [Vec.add, Vec.eval]⟩
  | 0, .leaf x, .leaf y, _, _ => ⟨trivial, fun _ => rfl⟩
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
    have ⟨hwl, hel⟩ := Vec.add_spec hl1 hl2
    have ⟨hwr, her⟩ := Vec.add_spec hr1 hr2
    refine ⟨⟨hwl, hwr⟩, fun m => ?_⟩
    simp only [Vec.add, Vec.eval]
    cases bit m d <;> simp [hel, her]
  | 0, .node _ _, .leaf _, h1, _ => h1.elim
  | 0, .leaf _, .node _ _, _, h2 => h2.elim
  | 0, .node _ _, .node _ _, h1, _ => h1.elim
  | _ + 1, .leaf _, .leaf _, h1, _ => h1.elim
  | _ + 1, .leaf _, .node _ _, h1, _ => h1.elim
  | _ + 1, .node _ _, .leaf _, _, h2 => h2.elim

def Vec.isZero : Vec → Bool
  | .z => true
  | .leaf x => Nat.beq x 0
  | .node l r => l.isZero && r.isZero

theorem Vec.isZero_sound : ∀ {d : Nat} {v : Vec}, v.WF d → v.isZero = true →
    ∀ m, v.eval d m = 0
  | _, .z, _, _, _ => rfl
  | 0, .leaf x, _, h, _ => Nat.eq_of_beq_eq_true h
  | d + 1, .node l r, ⟨hl, hr⟩, h, m => by
    simp only [Vec.isZero, Bool.and_eq_true] at h
    simp only [Vec.eval]
    cases bit m d
    · exact Vec.isZero_sound hl h.1 m
    · exact Vec.isZero_sound hr h.2 m
  | 0, .node _ _, hwf, _, _ => hwf.elim
  | _ + 1, .leaf _, hwf, _, _ => hwf.elim

def Vec.geAll : Vec → Vec → Bool
  | _, .z => true
  | .z, v => v.isZero
  | .leaf x, .leaf y => Nat.ble y x
  | .node l1 r1, .node l2 r2 => l1.geAll l2 && r1.geAll r2
  | _, _ => false

theorem Vec.geAll_sound : ∀ {d : Nat} {v1 v2 : Vec}, v1.WF d → v2.WF d →
    v1.geAll v2 = true → ∀ m, v2.eval d m ≤ v1.eval d m
  | _, _, .z, _, _, _, _ => Nat.zero_le _
  | _, .z, .leaf y, _, h2, h, m => by
    rw [Vec.isZero_sound h2 h m]; exact Nat.zero_le _
  | _, .z, .node l2 r2, _, h2, h, m => by
    rw [Vec.isZero_sound h2 h m]; exact Nat.zero_le _
  | 0, .leaf x, .leaf y, _, _, h, _ => Nat.le_of_ble_eq_true h
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩, h, m => by
    simp only [Vec.geAll, Bool.and_eq_true] at h
    simp only [Vec.eval]
    cases bit m d
    · exact Vec.geAll_sound hl1 hl2 h.1 m
    · exact Vec.geAll_sound hr1 hr2 h.2 m
  | 0, .node _ _, .leaf _, h1, _, _, _ => h1.elim
  | 0, .leaf _, .node _ _, _, h2, _, _ => h2.elim
  | 0, .node _ _, .node _ _, h1, _, _, _ => h1.elim
  | _ + 1, .leaf _, .leaf _, h1, _, _, _ => h1.elim
  | _ + 1, .leaf _, .node _ _, h1, _, _, _ => h1.elim
  | _ + 1, .node _ _, .leaf _, _, h2, _, _ => h2.elim

def Vec.lane0 : Vec → Nat
  | .z => 0
  | .leaf x => x
  | .node l _ => l.lane0

theorem Vec.lane0_eq : ∀ {d : Nat} {v : Vec}, v.WF d → v.lane0 = v.eval d 0
  | _, .z, _ => rfl
  | 0, .leaf _, _ => rfl
  | d + 1, .node l _, ⟨hl, _⟩ => by
    simp only [Vec.lane0, Vec.eval, bit_zero, Bool.false_eq_true, ↓reduceIte]
    exact Vec.lane0_eq hl
  | 0, .node _ _, hwf => hwf.elim
  | _ + 1, .leaf _, hwf => hwf.elim

def Vec.dot : Vec → Vec → Nat
  | .z, _ => 0
  | _, .z => 0
  | .leaf x, .leaf y => x * y
  | .node l1 r1, .node l2 r2 => l1.dot l2 + r1.dot r2
  | _, _ => 0

private theorem sumFin_split_pow2 (d : Nat) (f : Nat → Nat) :
    sumFin (2 ^ (d + 1)) f = sumFin (2 ^ d) f + sumFin (2 ^ d) (fun t => f (2 ^ d + t)) := by
  have hsplit : ∀ (base len : Nat) (h : Nat → Nat),
      sumFin (base + len) h = sumFin base h + sumFin len (fun t => h (base + t)) := by
    intro base len h
    induction len with
    | zero => simp [sumFin]
    | succ len ih => rw [← Nat.add_assoc, sumFin, ih, sumFin, Nat.add_assoc]
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
  rw [hpow, hsplit]

theorem Vec.dot_eq : ∀ {d : Nat} {v1 v2 : Vec}, v1.WF d → v2.WF d →
    v1.dot v2 = dotSum (2 ^ d) (v1.eval d) (v2.eval d)
  | d, .z, v2, _, _ => by
    simp only [Vec.dot, dotSum, Vec.eval, Nat.zero_mul]
    exact (sumFin_zero (2 ^ d)).symm
  | d, .leaf x, .z, _, _ => by
    simp only [Vec.dot, dotSum, Vec.eval, Nat.mul_zero]
    exact (sumFin_zero (2 ^ d)).symm
  | d, .node l1 r1, .z, _, _ => by
    simp only [Vec.dot, dotSum, Vec.eval, Nat.mul_zero]
    exact (sumFin_zero (2 ^ d)).symm
  | 0, .leaf x, .leaf y, _, _ => by
    simp [Vec.dot, dotSum, sumFin, Vec.eval]
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
    simp only [Vec.dot]
    rw [Vec.dot_eq hl1 hl2, Vec.dot_eq hr1 hr2]
    unfold dotSum
    rw [sumFin_split_pow2 d]
    congr 1
    · apply sumFin_congr
      intro m hm
      simp only [Vec.eval, bit_eq_false_of_lt hm, Bool.false_eq_true, ↓reduceIte]
    · apply sumFin_congr
      intro t ht
      have hbt : bit (2 ^ d + t) d = true := by
        rw [Nat.add_comm]; exact bit_add_pow2_self (bit_eq_false_of_lt ht)
      simp only [Vec.eval, hbt, ↓reduceIte]
      have hcong1 : r1.eval d (2 ^ d + t) = r1.eval d t :=
        Vec.eval_bit_congr hr1 (fun i hi => by
          rw [Nat.add_comm]; exact bit_add_pow2_ne (bit_eq_false_of_lt ht) (by omega))
      have hcong2 : r2.eval d (2 ^ d + t) = r2.eval d t :=
        Vec.eval_bit_congr hr2 (fun i hi => by
          rw [Nat.add_comm]; exact bit_add_pow2_ne (bit_eq_false_of_lt ht) (by omega))
      rw [hcong1, hcong2]
  | 0, .node _ _, .leaf _, h1, _ => h1.elim
  | 0, .leaf _, .node _ _, _, h2 => h2.elim
  | 0, .node _ _, .node _ _, h1, _ => h1.elim
  | _ + 1, .leaf _, .leaf _, h1, _ => h1.elim
  | _ + 1, .leaf _, .node _ _, h1, _ => h1.elim
  | _ + 1, .node _ _, .leaf _, _, h2 => h2.elim

/-! ## Row-by-row column transitions on `Vec` -/

def vecAbsent : Vec → Nat → Nat → Vec
  | .z, _, _ => .z
  | .node l ri, d + 1, r =>
    if d == r then .node l .z
    else .node (vecAbsent l d r) (vecAbsent ri d r)
  | v, _, _ => v

theorem vecAbsent_spec : ∀ {d r : Nat} {v : Vec}, v.WF d → r < d →
    (vecAbsent v d r).WF d ∧
    ∀ m < 2 ^ d, (vecAbsent v d r).eval d m = fwdRowStepAbsent r (v.eval d) m
  | _, _, .z, _, _ => ⟨trivial, fun m _ => by simp [vecAbsent, Vec.eval, fwdRowStepAbsent]⟩
  | d + 1, r, .node l ri, ⟨hl, hri⟩, hr => by
    simp only [vecAbsent]
    by_cases hdr : d = r
    · subst hdr
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨⟨hl, trivial⟩, fun m _ => ?_⟩
      simp only [Vec.eval, fwdRowStepAbsent]
      cases bit m d <;> rfl
    · have hne : (d == r) = false := beq_false_of_ne hdr
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have ⟨hwl, hel⟩ := vecAbsent_spec (r := r) hl (by omega)
      have ⟨hwr, her⟩ := vecAbsent_spec (r := r) hri (by omega)
      refine ⟨⟨hwl, hwr⟩, fun m hm => ?_⟩
      simp only [Vec.eval, fwdRowStepAbsent]
      cases hbd : bit m d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hel m (lt_pow2_of_bit_false hm hbd)
      · simp only [↓reduceIte]
        have hle := pow2_le_of_bit hbd
        have hlt : m - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hm; omega
        have hbr : bit (m - 2 ^ d) r = bit m r := bit_sub_pow2_ne hbd (by omega)
        have hcong : ∀ (u : Vec), u.WF d → u.eval d m = u.eval d (m - 2 ^ d) := fun u hu =>
          Vec.eval_bit_congr hu (fun i hi => (bit_sub_pow2_ne hbd (by omega)).symm)
        rw [hcong _ hwr, her (m - 2 ^ d) hlt, fwdRowStepAbsent, hbr, hcong _ hri]
  | 0, _, .leaf _, _, hr => by omega
  | 0, _, .node _ _, hwf, _ => hwf.elim
  | _ + 1, _, .leaf _, hwf, _ => hwf.elim

def vecSwap : Vec → Nat → Nat → Vec
  | .z, _, _ => .z
  | .node l ri, d + 1, r =>
    if d == r then .node ri l
    else .node (vecSwap l d r) (vecSwap ri d r)
  | v, _, _ => v

theorem vecSwap_spec : ∀ {d r : Nat} {v : Vec}, v.WF d → r < d →
    (vecSwap v d r).WF d ∧
    ∀ m < 2 ^ d, (vecSwap v d r).eval d m =
      if bit m r then v.eval d (m - 2 ^ r) else v.eval d (m + 2 ^ r)
  | _, _, .z, _, _ => ⟨trivial, fun m _ => by simp [vecSwap, Vec.eval]⟩
  | d + 1, r, .node l ri, ⟨hl, hri⟩, hr => by
    simp only [vecSwap]
    by_cases hdr : d = r
    · subst hdr
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨⟨hri, hl⟩, fun m hm => ?_⟩
      simp only [Vec.eval]
      by_cases hbd : bit m d = true
      · rw [if_pos hbd, if_pos hbd, bit_sub_pow2_self hbd, if_neg (by decide)]
        exact Vec.eval_bit_congr hl (fun i hi => (bit_sub_pow2_ne hbd (by omega)).symm)
      · have hbf : bit m d = false := Bool.eq_false_iff.mpr hbd
        rw [if_neg hbd, if_neg hbd, bit_add_pow2_self hbf, if_pos rfl]
        exact Vec.eval_bit_congr hri (fun i hi => (bit_add_pow2_ne hbf (by omega)).symm)
    · have hne : (d == r) = false := beq_false_of_ne hdr
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have ⟨hwl, hel⟩ := vecSwap_spec (r := r) hl (by omega)
      have ⟨hwr, her⟩ := vecSwap_spec (r := r) hri (by omega)
      refine ⟨⟨hwl, hwr⟩, fun m hm => ?_⟩
      simp only [Vec.eval]
      by_cases hbd : bit m d = true
      · rw [if_pos hbd]
        have hle := pow2_le_of_bit hbd
        have hlt : m - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hm; omega
        have hbr : bit (m - 2 ^ d) r = bit m r := bit_sub_pow2_ne hbd (by omega)
        have hcong : ∀ (u : Vec), u.WF d → u.eval d m = u.eval d (m - 2 ^ d) := fun u hu =>
          Vec.eval_bit_congr hu (fun i hi => (bit_sub_pow2_ne hbd (by omega)).symm)
        rw [hcong _ hwr, her (m - 2 ^ d) hlt, hbr]
        by_cases hmr : bit m r = true
        · rw [if_pos hmr, if_pos hmr, bit_sub_pow2_ne hmr (by omega), if_pos hbd]
          exact Vec.eval_bit_congr hri (fun i hi => by
            have h1 := bit_sub_pow2_ne (i := d) (j := i) hbd (by omega)
            by_cases hir : i = r
            · subst hir
              have hbr2 : bit (m - 2 ^ d) i = true := by rw [hbr]; exact hmr
              rw [bit_sub_pow2_self hbr2, bit_sub_pow2_self hmr]
            · have hbr2 : bit (m - 2 ^ d) r = true := by rw [hbr]; exact hmr
              rw [bit_sub_pow2_ne hbr2 hir, bit_sub_pow2_ne hmr hir, h1])
        · have hmf : bit m r = false := Bool.eq_false_iff.mpr hmr
          rw [if_neg hmr, if_neg hmr, bit_add_pow2_ne hmf (by omega), if_pos hbd]
          exact Vec.eval_bit_congr hri (fun i hi => by
            have h1 := bit_sub_pow2_ne (i := d) (j := i) hbd (by omega)
            by_cases hir : i = r
            · subst hir
              have hbr2 : bit (m - 2 ^ d) i = false := by rw [hbr]; exact hmf
              rw [bit_add_pow2_self hbr2, bit_add_pow2_self hmf]
            · have hbr2 : bit (m - 2 ^ d) r = false := by rw [hbr]; exact hmf
              rw [bit_add_pow2_ne hbr2 hir, bit_add_pow2_ne hmf hir, h1])
      · have hbf : bit m d = false := Bool.eq_false_iff.mpr hbd
        rw [if_neg hbd, hel m (lt_pow2_of_bit_false hm hbf)]
        by_cases hmr : bit m r = true
        · rw [if_pos hmr, if_pos hmr, bit_sub_pow2_ne hmr (by omega), hbf, if_neg (by decide)]
        · have hmf : bit m r = false := Bool.eq_false_iff.mpr hmr
          rw [if_neg hmr, if_neg hmr, bit_add_pow2_ne hmf (by omega), hbf, if_neg (by decide)]
  | 0, _, .leaf _, _, hr => by omega
  | 0, _, .node _ _, hwf, _ => hwf.elim
  | _ + 1, _, .leaf _, hwf, _ => hwf.elim

def vecFwdPresent : Vec → Nat → Nat → Vec
  | .z, _, _ => .z
  | .node l ri, d + 2, r =>
    if d == r then
      let (ll, lr) := l.split
      let (rl, rr) := ri.split
      .node (.node lr ll) (.node (rr.add ll) rl)
    else
      .node (vecFwdPresent l (d + 1) r) (vecFwdPresent ri (d + 1) r)
  | v, _, _ => v

def vecBwdPresent : Vec → Nat → Nat → Vec
  | .z, _, _ => .z
  | .node l ri, d + 2, r =>
    if d == r then
      let (ll, lr) := l.split
      let (rl, rr) := ri.split
      .node (.node (lr.add rl) ll) (.node rr rl)
    else
      .node (vecBwdPresent l (d + 1) r) (vecBwdPresent ri (d + 1) r)
  | v, _, _ => v

theorem vecFwdPresent_spec : ∀ {d r : Nat} {v : Vec}, v.WF d → r + 1 < d →
    (vecFwdPresent v d r).WF d ∧
    ∀ m < 2 ^ d, (vecFwdPresent v d r).eval d m = fwdRowStepPresent d r (v.eval d) m
  | _, _, .z, _, _ => ⟨trivial, fun m _ => by
      simp only [vecFwdPresent, Vec.eval, fwdRowStepPresent]
      split <;> simp⟩
  | d + 2, r, .node l ri, ⟨hl, hri⟩, hr => by
    simp only [vecFwdPresent]
    by_cases hdr : d = r
    · subst hdr
      simp only [beq_self_eq_true, ↓reduceIte]
      have ⟨hll, hlr, hevl⟩ := Vec.split_spec hl
      have ⟨hrl, hrr, hevr⟩ := Vec.split_spec hri
      have ⟨hadd_wf, hadd_ev⟩ := Vec.add_spec hrr hll
      refine ⟨⟨⟨hlr, hll⟩, ⟨hadd_wf, hrl⟩⟩, fun m hm => ?_⟩
      simp only [Vec.eval, fwdRowStepPresent]
      have hr1 : d + 1 < d + 2 := by omega
      by_cases h1 : bit m (d + 1) = true
      · rw [if_pos h1]
        by_cases h0 : bit m d = true
        · rw [if_pos h0, if_pos h0, bit_sub_pow2_ne h0 (by omega), h1, if_pos rfl,
              hevr (m - 2 ^ d), bit_sub_pow2_self h0, if_neg (by decide)]
          exact Vec.eval_bit_congr hrl (fun i hi => (bit_sub_pow2_ne h0 (by omega)).symm)
        · have h0f : bit m d = false := Bool.eq_false_iff.mpr h0
          rw [if_neg h0, if_neg h0, hadd_ev m,
              bit_add_pow2_ne h0f (by omega), h1, if_pos rfl,
              hevr (m + 2 ^ d), bit_add_pow2_self h0f, if_pos rfl]
          simp only [hr1, h1, decide_true, Bool.and_true, ↓reduceIte]
          rw [bit_sub_pow2_self h1, if_neg (by decide),
              hevl (m - 2 ^ (d + 1)), bit_sub_pow2_ne h1 (by omega), h0f, if_neg (by decide)]
          congr 1
          · exact Vec.eval_bit_congr hrr (fun i hi => (bit_add_pow2_ne h0f (by omega)).symm)
          · exact Vec.eval_bit_congr hll (fun i hi => (bit_sub_pow2_ne h1 (by omega)).symm)
      · have h1f : bit m (d + 1) = false := Bool.eq_false_iff.mpr h1
        rw [if_neg h1]
        by_cases h0 : bit m d = true
        · rw [if_pos h0, if_pos h0, bit_sub_pow2_ne h0 (by omega), h1f, if_neg (by decide),
              hevl (m - 2 ^ d), bit_sub_pow2_self h0, if_neg (by decide)]
          exact Vec.eval_bit_congr hll (fun i hi => (bit_sub_pow2_ne h0 (by omega)).symm)
        · have h0f : bit m d = false := Bool.eq_false_iff.mpr h0
          rw [if_neg h0, if_neg h0, bit_add_pow2_ne h0f (by omega), h1f, if_neg (by decide),
              hevl (m + 2 ^ d), bit_add_pow2_self h0f, if_pos rfl]
          simp only [hr1, h1f, decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact Vec.eval_bit_congr hlr (fun i hi => (bit_add_pow2_ne h0f (by omega)).symm)
    · have hne : (d == r) = false := beq_false_of_ne hdr
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have ⟨hwl, hel⟩ := vecFwdPresent_spec (r := r) hl (by omega)
      have ⟨hwr, her⟩ := vecFwdPresent_spec (r := r) hri (by omega)
      refine ⟨⟨hwl, hwr⟩, fun m hm => ?_⟩
      simp only [Vec.eval, fwdRowStepPresent]
      have hr1_hi : r + 1 < d + 2 := hr
      have hr1_lo : r + 1 < d + 1 := by omega
      by_cases hbd : bit m (d + 1) = true
      · rw [if_pos hbd]
        have hle := pow2_le_of_bit hbd
        have hlt : m - 2 ^ (d + 1) < 2 ^ (d + 1) := by rw [Nat.pow_succ] at hm; omega
        have hcong : ∀ (u : Vec), u.WF (d + 1) → u.eval (d + 1) m = u.eval (d + 1) (m - 2 ^ (d + 1)) :=
          fun u hu => Vec.eval_bit_congr hu (fun i hi => (bit_sub_pow2_ne hbd (by omega)).symm)
        rw [hcong _ hwr, her (m - 2 ^ (d + 1)) hlt, fwdRowStepPresent]
        have hbr : bit (m - 2 ^ (d + 1)) r = bit m r := bit_sub_pow2_ne hbd (by omega)
        have hbr1 : bit (m - 2 ^ (d + 1)) (r + 1) = bit m (r + 1) := bit_sub_pow2_ne hbd (by omega)
        rw [hbr]
        by_cases hmr : bit m r = true
        · rw [if_pos hmr, if_pos hmr, bit_sub_pow2_ne hmr (by omega), if_pos hbd]
          exact Vec.eval_bit_congr hri (fun i hi => by
            have h1 := bit_sub_pow2_ne (i := d + 1) (j := i) hbd (by omega)
            by_cases hir : i = r
            · subst hir
              have hbr2 : bit (m - 2 ^ (d + 1)) i = true := by rw [hbr]; exact hmr
              rw [bit_sub_pow2_self hbr2, bit_sub_pow2_self hmr]
            · have hbr2 : bit (m - 2 ^ (d + 1)) r = true := by rw [hbr]; exact hmr
              rw [bit_sub_pow2_ne hbr2 hir, bit_sub_pow2_ne hmr hir, h1])
        · have hmf : bit m r = false := Bool.eq_false_iff.mpr hmr
          rw [if_neg hmr, if_neg hmr, bit_add_pow2_ne hmf (by omega), if_pos hbd]
          congr 1
          · exact Vec.eval_bit_congr hri (fun i hi => by
              have h1 := bit_sub_pow2_ne (i := d + 1) (j := i) hbd (by omega)
              by_cases hir : i = r
              · subst hir
                have hbr2 : bit (m - 2 ^ (d + 1)) i = false := by rw [hbr]; exact hmf
                rw [bit_add_pow2_self hbr2, bit_add_pow2_self hmf]
              · have hbr2 : bit (m - 2 ^ (d + 1)) r = false := by rw [hbr]; exact hmf
                rw [bit_add_pow2_ne hbr2 hir, bit_add_pow2_ne hmf hir, h1])
          · rw [hbr1]
            simp only [hr1_lo, hr1_hi, decide_true, Bool.true_and]
            by_cases hm1 : bit m (r + 1) = true
            · rw [if_pos hm1, if_pos hm1, bit_sub_pow2_ne hm1 (by omega), if_pos hbd]
              exact Vec.eval_bit_congr hri (fun i hi => by
                have h1 := bit_sub_pow2_ne (i := d + 1) (j := i) hbd (by omega)
                by_cases hir : i = r + 1
                · subst hir
                  have hbr2 : bit (m - 2 ^ (d + 1)) (r + 1) = true := by rw [hbr1]; exact hm1
                  rw [bit_sub_pow2_self hbr2, bit_sub_pow2_self hm1]
                · have hbr2 : bit (m - 2 ^ (d + 1)) (r + 1) = true := by rw [hbr1]; exact hm1
                  rw [bit_sub_pow2_ne hbr2 hir, bit_sub_pow2_ne hm1 hir, h1])
            · simp [hm1]
      · have hbf : bit m (d + 1) = false := Bool.eq_false_iff.mpr hbd
        rw [if_neg hbd, hel m (lt_pow2_of_bit_false hm hbf), fwdRowStepPresent]
        by_cases hmr : bit m r = true
        · rw [if_pos hmr, if_pos hmr, bit_sub_pow2_ne hmr (by omega), hbf, if_neg (by decide)]
        · have hmf : bit m r = false := Bool.eq_false_iff.mpr hmr
          rw [if_neg hmr, if_neg hmr, bit_add_pow2_ne hmf (by omega), hbf]
          simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1
          simp only [hr1_lo, hr1_hi, decide_true, Bool.true_and]
          by_cases hm1 : bit m (r + 1) = true
          · rw [if_pos hm1, if_pos hm1, bit_sub_pow2_ne hm1 (by omega), hbf]
            simp only [Bool.false_eq_true, ↓reduceIte]
          · simp [hm1]
  | 0, _, .leaf _, _, hr => by omega
  | 0, _, .node _ _, hwf, _ => hwf.elim
  | 1, _, .leaf _, hwf, _ => hwf.elim
  | 1, _, .node _ _, _, hr => by omega
  | _ + 2, _, .leaf _, hwf, _ => hwf.elim

theorem vecBwdPresent_spec : ∀ {d r : Nat} {v : Vec}, v.WF d → r + 1 < d →
    (vecBwdPresent v d r).WF d ∧
    ∀ m < 2 ^ d, (vecBwdPresent v d r).eval d m = bwdRowStepPresent d r (v.eval d) m
  | _, _, .z, _, _ => ⟨trivial, fun m _ => by
      simp only [vecBwdPresent, Vec.eval, bwdRowStepPresent]
      split <;> simp⟩
  | d + 2, r, .node l ri, ⟨hl, hri⟩, hr => by
    simp only [vecBwdPresent]
    by_cases hdr : d = r
    · subst hdr
      simp only [beq_self_eq_true, ↓reduceIte]
      have ⟨hll, hlr, hevl⟩ := Vec.split_spec hl
      have ⟨hrl, hrr, hevr⟩ := Vec.split_spec hri
      have ⟨hadd_wf, hadd_ev⟩ := Vec.add_spec hlr hrl
      refine ⟨⟨⟨hadd_wf, hll⟩, ⟨hrr, hrl⟩⟩, fun m hm => ?_⟩
      simp only [Vec.eval, bwdRowStepPresent]
      have hr1 : d + 1 < d + 2 := by omega
      by_cases h1 : bit m (d + 1) = true
      · rw [if_pos h1]
        by_cases h0 : bit m d = true
        · rw [if_pos h0, if_pos h0, bit_sub_pow2_ne h0 (by omega), h1, if_pos rfl,
              hevr (m - 2 ^ d), bit_sub_pow2_self h0, if_neg (by decide)]
          exact Vec.eval_bit_congr hrl (fun i hi => (bit_sub_pow2_ne h0 (by omega)).symm)
        · have h0f : bit m d = false := Bool.eq_false_iff.mpr h0
          rw [if_neg h0, if_neg h0, bit_add_pow2_ne h0f (by omega), h1, if_pos rfl,
              hevr (m + 2 ^ d), bit_add_pow2_self h0f, if_pos rfl]
          simp only [hr1, h1, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, Nat.add_zero]
          exact Vec.eval_bit_congr hrr (fun i hi => (bit_add_pow2_ne h0f (by omega)).symm)
      · have h1f : bit m (d + 1) = false := Bool.eq_false_iff.mpr h1
        rw [if_neg h1]
        by_cases h0 : bit m d = true
        · rw [if_pos h0, if_pos h0, bit_sub_pow2_ne h0 (by omega), h1f, if_neg (by decide),
              hevl (m - 2 ^ d), bit_sub_pow2_self h0, if_neg (by decide)]
          exact Vec.eval_bit_congr hll (fun i hi => (bit_sub_pow2_ne h0 (by omega)).symm)
        · have h0f : bit m d = false := Bool.eq_false_iff.mpr h0
          rw [if_neg h0, if_neg h0, hadd_ev m,
              bit_add_pow2_ne h0f (by omega), h1f, if_neg (by decide),
              hevl (m + 2 ^ d), bit_add_pow2_self h0f, if_pos rfl]
          simp only [hr1, h1f, decide_true, Bool.not_false, Bool.and_true, ↓reduceIte]
          rw [bit_add_pow2_self h1f, if_pos rfl,
              hevr (m + 2 ^ (d + 1)), bit_add_pow2_ne h1f (by omega), h0f, if_neg (by decide)]
          congr 1
          · exact Vec.eval_bit_congr hlr (fun i hi => (bit_add_pow2_ne h0f (by omega)).symm)
          · exact Vec.eval_bit_congr hrl (fun i hi => (bit_add_pow2_ne h1f (by omega)).symm)
    · have hne : (d == r) = false := beq_false_of_ne hdr
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have ⟨hwl, hel⟩ := vecBwdPresent_spec (r := r) hl (by omega)
      have ⟨hwr, her⟩ := vecBwdPresent_spec (r := r) hri (by omega)
      refine ⟨⟨hwl, hwr⟩, fun m hm => ?_⟩
      simp only [Vec.eval, bwdRowStepPresent]
      have hr1_hi : r + 1 < d + 2 := hr
      have hr1_lo : r + 1 < d + 1 := by omega
      by_cases hbd : bit m (d + 1) = true
      · rw [if_pos hbd]
        have hle := pow2_le_of_bit hbd
        have hlt : m - 2 ^ (d + 1) < 2 ^ (d + 1) := by rw [Nat.pow_succ] at hm; omega
        have hcong : ∀ (u : Vec), u.WF (d + 1) → u.eval (d + 1) m = u.eval (d + 1) (m - 2 ^ (d + 1)) :=
          fun u hu => Vec.eval_bit_congr hu (fun i hi => (bit_sub_pow2_ne hbd (by omega)).symm)
        rw [hcong _ hwr, her (m - 2 ^ (d + 1)) hlt, bwdRowStepPresent]
        have hbr : bit (m - 2 ^ (d + 1)) r = bit m r := bit_sub_pow2_ne hbd (by omega)
        have hbr1 : bit (m - 2 ^ (d + 1)) (r + 1) = bit m (r + 1) := bit_sub_pow2_ne hbd (by omega)
        rw [hbr]
        by_cases hmr : bit m r = true
        · rw [if_pos hmr, if_pos hmr, bit_sub_pow2_ne hmr (by omega), if_pos hbd]
          exact Vec.eval_bit_congr hri (fun i hi => by
            have h1 := bit_sub_pow2_ne (i := d + 1) (j := i) hbd (by omega)
            by_cases hir : i = r
            · subst hir
              have hbr2 : bit (m - 2 ^ (d + 1)) i = true := by rw [hbr]; exact hmr
              rw [bit_sub_pow2_self hbr2, bit_sub_pow2_self hmr]
            · have hbr2 : bit (m - 2 ^ (d + 1)) r = true := by rw [hbr]; exact hmr
              rw [bit_sub_pow2_ne hbr2 hir, bit_sub_pow2_ne hmr hir, h1])
        · have hmf : bit m r = false := Bool.eq_false_iff.mpr hmr
          rw [if_neg hmr, if_neg hmr, bit_add_pow2_ne hmf (by omega), if_pos hbd]
          congr 1
          · exact Vec.eval_bit_congr hri (fun i hi => by
              have h1 := bit_sub_pow2_ne (i := d + 1) (j := i) hbd (by omega)
              by_cases hir : i = r
              · subst hir
                have hbr2 : bit (m - 2 ^ (d + 1)) i = false := by rw [hbr]; exact hmf
                rw [bit_add_pow2_self hbr2, bit_add_pow2_self hmf]
              · have hbr2 : bit (m - 2 ^ (d + 1)) r = false := by rw [hbr]; exact hmf
                rw [bit_add_pow2_ne hbr2 hir, bit_add_pow2_ne hmf hir, h1])
          · rw [hbr1]
            simp only [hr1_lo, hr1_hi, decide_true, Bool.true_and]
            by_cases hm1 : bit m (r + 1) = false
            · simp only [hm1, Bool.not_false, ↓reduceIte]
              rw [bit_add_pow2_ne hm1 (by omega), if_pos hbd]
              exact Vec.eval_bit_congr hri (fun i hi => by
                have h1 := bit_sub_pow2_ne (i := d + 1) (j := i) hbd (by omega)
                by_cases hir : i = r + 1
                · subst hir
                  have hbr2 : bit (m - 2 ^ (d + 1)) (r + 1) = false := by rw [hbr1]; exact hm1
                  rw [bit_add_pow2_self hbr2, bit_add_pow2_self hm1]
                · have hbr2 : bit (m - 2 ^ (d + 1)) (r + 1) = false := by rw [hbr1]; exact hm1
                  rw [bit_add_pow2_ne hbr2 hir, bit_add_pow2_ne hm1 hir, h1])
            · have hm1t : bit m (r + 1) = true := by
                cases h : bit m (r + 1) with | true => rfl | false => exact absurd h hm1
              simp [hm1t]
      · have hbf : bit m (d + 1) = false := Bool.eq_false_iff.mpr hbd
        rw [if_neg hbd, hel m (lt_pow2_of_bit_false hm hbf), bwdRowStepPresent]
        by_cases hmr : bit m r = true
        · rw [if_pos hmr, if_pos hmr, bit_sub_pow2_ne hmr (by omega), hbf, if_neg (by decide)]
        · have hmf : bit m r = false := Bool.eq_false_iff.mpr hmr
          rw [if_neg hmr, if_neg hmr, bit_add_pow2_ne hmf (by omega), hbf]
          simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1
          simp only [hr1_lo, hr1_hi, decide_true, Bool.true_and]
          by_cases hm1 : bit m (r + 1) = false
          · simp only [hm1, Bool.not_false, ↓reduceIte]
            rw [bit_add_pow2_ne hm1 (by omega), hbf]
            simp only [Bool.false_eq_true, ↓reduceIte]
          · have hm1t : bit m (r + 1) = true := by
              cases h : bit m (r + 1) with | true => rfl | false => exact absurd h hm1
            simp [hm1t]
  | 0, _, .leaf _, _, hr => by omega
  | 0, _, .node _ _, hwf, _ => hwf.elim
  | 1, _, .leaf _, hwf, _ => hwf.elim
  | 1, _, .node _ _, _, hr => by omega
  | _ + 2, _, .leaf _, hwf, _ => hwf.elim

/-! ## Full column operators on `Vec` -/

def vecFwdRow (a r col : Nat) (v : Vec) : Vec :=
  if bit col r then
    if r + 1 < a then vecFwdPresent v a r else vecSwap v a r
  else
    vecAbsent v a r

def vecBwdRow (a r col : Nat) (v : Vec) : Vec :=
  if bit col r then
    if r + 1 < a then vecBwdPresent v a r else vecSwap v a r
  else
    vecAbsent v a r

def vecFwdColFrom (a col : Nat) : Nat → Vec → Vec
  | 0, v => v
  | k + 1, v => vecFwdRow a k col (vecFwdColFrom a col k v)

def vecFwdCol (a col : Nat) (v : Vec) : Vec := vecFwdColFrom a col a v

def vecBwdColFrom (a col : Nat) : Nat → Vec → Vec
  | 0, v => v
  | k + 1, v => vecBwdColFrom a col k (vecBwdRow a k col v)

def vecBwdCol (a col : Nat) (v : Vec) : Vec := vecBwdColFrom a col a v

theorem vecFwdRow_spec {a r col : Nat} {v : Vec} (hwf : v.WF a) (hr : r < a) :
    (vecFwdRow a r col v).WF a ∧
    ∀ m < 2 ^ a, (vecFwdRow a r col v).eval a m = fwdRowStep a r col (v.eval a) m := by
  unfold vecFwdRow fwdRowStep
  by_cases hc : bit col r = true
  · rw [if_pos hc, if_pos hc]
    by_cases hr1 : r + 1 < a
    · rw [if_pos hr1]; exact vecFwdPresent_spec hwf hr1
    · rw [if_neg hr1]
      have ⟨hw, he⟩ := vecSwap_spec hwf hr
      refine ⟨hw, fun m hm => ?_⟩
      rw [he m hm]
      simp only [fwdRowStepPresent, hr1, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero]
  · rw [if_neg hc, if_neg hc]; exact vecAbsent_spec hwf hr

theorem vecBwdRow_spec {a r col : Nat} {v : Vec} (hwf : v.WF a) (hr : r < a) :
    (vecBwdRow a r col v).WF a ∧
    ∀ m < 2 ^ a, (vecBwdRow a r col v).eval a m = bwdRowStep a r col (v.eval a) m := by
  unfold vecBwdRow bwdRowStep
  by_cases hc : bit col r = true
  · rw [if_pos hc, if_pos hc]
    by_cases hr1 : r + 1 < a
    · rw [if_pos hr1]; exact vecBwdPresent_spec hwf hr1
    · rw [if_neg hr1]
      have ⟨hw, he⟩ := vecSwap_spec hwf hr
      refine ⟨hw, fun m hm => ?_⟩
      rw [he m hm]
      simp only [bwdRowStepPresent, hr1, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero]
  · rw [if_neg hc, if_neg hc]
    have ⟨hw, he⟩ := vecAbsent_spec hwf hr
    exact ⟨hw, fun m hm => he m hm⟩

theorem vecFwdCol_spec {a col : Nat} {v : Vec} (hwf : v.WF a) :
    (vecFwdCol a col v).WF a ∧
    ∀ m < 2 ^ a, (vecFwdCol a col v).eval a m = fwdCol a col (v.eval a) m := by
  have haux : ∀ k, k ≤ a →
      (vecFwdColFrom a col k v).WF a ∧
      ∀ m < 2 ^ a, (vecFwdColFrom a col k v).eval a m = fwdColFrom a col k (v.eval a) m := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hwf, fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      have ⟨hw_p, he_p⟩ := ih (by omega)
      have ⟨hw_n, he_n⟩ := vecFwdRow_spec (col := col) hw_p (by omega : k < a)
      refine ⟨hw_n, fun m hm => ?_⟩
      simp only [vecFwdColFrom, fwdColFrom]
      rw [he_n m hm]
      simp only [fwdRowStep]
      split
      · simp only [fwdRowStepPresent]
        by_cases hmk : bit m k = true
        · rw [if_pos hmk, if_pos hmk]; exact he_p _ (sub_pow2_lt hm)
        · have hmf : bit m k = false := Bool.eq_false_iff.mpr hmk
          rw [if_neg hmk, if_neg hmk, he_p _ (add_pow2_lt hm (by omega) hmf)]
          congr 1
          by_cases h2 : (decide (k + 1 < a) && bit m (k + 1)) = true
          · rw [if_pos h2, if_pos h2]; exact he_p _ (sub_pow2_lt hm)
          · rw [if_neg h2, if_neg h2]
      · simp only [fwdRowStepAbsent]
        by_cases hmk : bit m k = true
        · simp [hmk]
        · simp [hmk, he_p m hm]
  exact haux a (Nat.le_refl _)

theorem vecBwdCol_spec {a col : Nat} {v : Vec} (hwf : v.WF a) :
    (vecBwdCol a col v).WF a ∧
    ∀ m < 2 ^ a, (vecBwdCol a col v).eval a m = bwdCol a col (v.eval a) m := by
  have haux : ∀ k, k ≤ a → ∀ w : Vec, w.WF a →
      (vecBwdColFrom a col k w).WF a ∧
      ∀ m < 2 ^ a, (vecBwdColFrom a col k w).eval a m = bwdColFrom a col k (w.eval a) m := by
    intro k
    induction k with
    | zero => intro _ w hw; exact ⟨hw, fun _ _ => rfl⟩
    | succ k ih =>
      intro hk w hw
      have ⟨hw1, he1⟩ := vecBwdRow_spec (col := col) hw (by omega : k < a)
      have ⟨hw2, he2⟩ := ih (by omega) _ hw1
      refine ⟨hw2, fun m hm => ?_⟩
      simp only [vecBwdColFrom, bwdColFrom]
      rw [he2 m hm]
      have hcongr : ∀ j, j ≤ a → ∀ f g : Nat → Nat, (∀ m' < 2 ^ a, f m' = g m') →
          ∀ m' < 2 ^ a, bwdColFrom a col j f m' = bwdColFrom a col j g m' := by
        intro j
        induction j with
        | zero => intro _ f g hfg m' hm'; exact hfg m' hm'
        | succ j ihj =>
          intro hj f g hfg m' hm'
          simp only [bwdColFrom]
          apply ihj (by omega) _ _ _ m' hm'
          intro m0 hm0
          simp only [bwdRowStep]
          split
          · simp only [bwdRowStepPresent]
            by_cases hmj : bit m0 j = true
            · rw [if_pos hmj, if_pos hmj]; exact hfg _ (sub_pow2_lt hm0)
            · have hmf : bit m0 j = false := Bool.eq_false_iff.mpr hmj
              rw [if_neg hmj, if_neg hmj, hfg _ (add_pow2_lt hm0 (by omega) hmf)]
              congr 1
              by_cases h2 : j + 1 < a ∧ bit m0 (j + 1) = false
              · have hb : (decide (j + 1 < a) && !bit m0 (j + 1)) = true := by simp [h2.1, h2.2]
                rw [if_pos hb, if_pos hb]; exact hfg _ (add_pow2_lt hm0 h2.1 h2.2)
              · have hb : (decide (j + 1 < a) && !bit m0 (j + 1)) = false := by
                  by_cases hj1 : j + 1 < a
                  · have hmt : bit m0 (j + 1) = true := by
                      cases hm1 : bit m0 (j + 1) with
                      | true => rfl
                      | false => exact absurd ⟨hj1, hm1⟩ h2
                    simp [hj1, hmt]
                  · simp [hj1]
                rw [if_neg (by simp [hb]), if_neg (by simp [hb])]
          · simp only [rowStepAbsent]
            by_cases hmj : bit m0 j = true
            · simp [hmj]
            · simp [hmj, hfg m0 hm0]
      exact hcongr k (by omega) _ _ he1 m hm
  exact haux a (Nat.le_refl _) v hwf

end PhaseDSwar
