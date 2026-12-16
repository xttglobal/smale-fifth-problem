/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

open Matrix

namespace Smale5.Gauss

/-- `SL(2, ℤ)`. -/
abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- A binary quadratic form `[a, 2b, c] = a x² + 2 b x y + c y²`. -/
@[ext] structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq, Repr

namespace Form

def eval (Q : Form) (x y : ℤ) : ℤ := Q.a * x ^ 2 + 2 * Q.b * x * y + Q.c * y ^ 2

/-- The determinant `b² − ac`. -/
def det (Q : Form) : ℤ := Q.b ^ 2 - Q.a * Q.c

/-- `Q∘S`, the form `x ↦ Q(S x)`. -/
def act (Q : Form) (S : Matrix (Fin 2) (Fin 2) ℤ) : Form where
  a := Q.eval (S 0 0) (S 1 0)
  b := Q.a * S 0 0 * S 0 1 + Q.b * (S 0 0 * S 1 1 + S 0 1 * S 1 0) + Q.c * S 1 0 * S 1 1
  c := Q.eval (S 0 1) (S 1 1)

lemma eval_act (Q : Form) (S : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℤ) :
    (Q.act S).eval x y = Q.eval (S 0 0 * x + S 0 1 * y) (S 1 0 * x + S 1 1 * y) := by
  simp only [act, eval]; ring

lemma act_mul (Q : Form) (S T : Matrix (Fin 2) (Fin 2) ℤ) : (Q.act S).act T = Q.act (S * T) := by
  ext <;> simp [act, eval, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma act_one (Q : Form) : Q.act 1 = Q := by
  ext <;> simp [act, eval]

lemma act_neg (Q : Form) (S : Matrix (Fin 2) (Fin 2) ℤ) : Q.act (-S) = Q.act S := by
  ext <;> simp [act, eval] <;> ring

lemma det_act (Q : Form) (S : Matrix (Fin 2) (Fin 2) ℤ) : (Q.act S).det = S.det ^ 2 * Q.det := by
  simp only [det, act, eval, Matrix.det_fin_two]; ring

lemma det_actSL (Q : Form) (S : SL2) : (Q.act S).det = Q.det := by
  rw [det_act, S.2]; ring

lemma act_SL_mul (Q : Form) (S T : SL2) : (Q.act S).act T = Q.act ↑(S * T) := by
  rw [act_mul, Matrix.SpecialLinearGroup.coe_mul]

lemma act_SL_neg (Q : Form) (S : SL2) : Q.act ↑(-S) = Q.act S := by
  rw [Matrix.SpecialLinearGroup.coe_neg, act_neg]

/-- **Reduced** (Lagarias, Def. 4.1), in integer form: `0 < b`, `b² < D`, `D < (|a| + b)²`,
and `|a| ≤ b ∨ (|a| − b)² < D`; for `D > 0` this is `0 < b < √D, √D − b < |a| < √D + b`
(`reduced_iff_real`). -/
def Reduced (D : ℤ) (Q : Form) : Prop :=
  0 < Q.b ∧ Q.b ^ 2 < D ∧ D < (|Q.a| + Q.b) ^ 2 ∧ (|Q.a| ≤ Q.b ∨ (|Q.a| - Q.b) ^ 2 < D)

instance (D : ℤ) : DecidablePred (Reduced D) := fun Q => by unfold Reduced; infer_instance

lemma reduced_iff_real {D : ℤ} (hD : 0 < D) (Q : Form) :
    Reduced D Q ↔ 0 < Q.b ∧ (Q.b : ℝ) < √(D : ℝ) ∧ √(D : ℝ) - Q.b < |(Q.a : ℝ)| ∧
      |(Q.a : ℝ)| < √(D : ℝ) + Q.b := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hs := Real.sqrt_pos.2 hD'
  have hss := Real.sq_sqrt hD'.le
  unfold Reduced
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' : (0 : ℝ) < Q.b := by exact_mod_cast h1
    refine ⟨h1, (Real.lt_sqrt h1'.le).2 (by exact_mod_cast h2), ?_, ?_⟩
    · have : √(D : ℝ) < |(Q.a : ℝ)| + Q.b :=
        (Real.sqrt_lt' (by positivity)).2 (by exact_mod_cast h3)
      linarith
    · rcases h4 with h4 | h4
      · have : |(Q.a : ℝ)| ≤ Q.b := by exact_mod_cast h4
        linarith
      · by_contra hc
        push Not at hc
        have h0 : √(D : ℝ) ≤ |(Q.a : ℝ)| - Q.b := by linarith
        have h5 : √(D : ℝ) ^ 2 ≤ (|(Q.a : ℝ)| - Q.b) ^ 2 := pow_le_pow_left₀ hs.le h0 2
        have h7 : (((|Q.a| - Q.b) ^ 2 : ℤ) : ℝ) < (D : ℝ) := by exact_mod_cast h4
        push_cast at h7
        linarith
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' : (0 : ℝ) < Q.b := by exact_mod_cast h1
    refine ⟨h1, by exact_mod_cast (Real.lt_sqrt h1'.le).1 h2, ?_, ?_⟩
    · have : √(D : ℝ) < |(Q.a : ℝ)| + Q.b := by linarith
      have := (Real.sqrt_lt' (by positivity)).1 this
      exact_mod_cast this
    · by_cases h : |Q.a| ≤ Q.b
      · exact Or.inl h
      · right
        push Not at h
        have h' : (0 : ℝ) < |(Q.a : ℝ)| - Q.b := by
          have : ((Q.b : ℤ) : ℝ) < ((|Q.a| : ℤ) : ℝ) := by exact_mod_cast h
          push_cast at this; linarith
        have : (|(Q.a : ℝ)| - Q.b) ^ 2 < (D : ℝ) := by
          have h5 : |(Q.a : ℝ)| - Q.b < √(D : ℝ) := by linarith
          nlinarith
        exact_mod_cast (by push_cast; exact this : (((|Q.a| - Q.b) ^ 2 : ℤ) : ℝ) < (D : ℝ))

end Form

/-! ### Integer square root and non-squares -/

/-- `⌊√D⌋` for `D ≥ 0`. -/
def isq (D : ℤ) : ℤ := (Nat.sqrt D.toNat : ℤ)

lemma isq_nonneg (D : ℤ) : 0 ≤ isq D := Nat.cast_nonneg _

lemma isq_sq_le {D : ℤ} (hD : 0 ≤ D) : isq D ^ 2 ≤ D := by
  have := Nat.sqrt_le' D.toNat
  unfold isq
  have h2 : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg hD
  calc ((Nat.sqrt D.toNat : ℕ) : ℤ) ^ 2 = ((Nat.sqrt D.toNat ^ 2 : ℕ) : ℤ) := by push_cast; ring
    _ ≤ ((D.toNat : ℕ) : ℤ) := by exact_mod_cast this
    _ = D := h2

lemma lt_isq_succ_sq {D : ℤ} (hD : 0 ≤ D) : D < (isq D + 1) ^ 2 := by
  have h1 : D.toNat < (Nat.sqrt D.toNat + 1) ^ 2 := Nat.lt_succ_sqrt' D.toNat
  unfold isq
  have h2 : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg hD
  have h3 : ((D.toNat : ℕ) : ℤ) < (((Nat.sqrt D.toNat + 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast h1
  rw [h2] at h3; push_cast at h3; exact h3

lemma isq_sq (x : ℤ) : isq (x ^ 2) = |x| := by
  unfold isq
  have : (x ^ 2).toNat = x.natAbs ^ 2 := by
    have : x ^ 2 = ((x.natAbs ^ 2 : ℕ) : ℤ) := by rw [Nat.cast_pow, Int.natAbs_sq]
    rw [this, Int.toNat_natCast]
  rw [this, Nat.sqrt_eq', Int.natCast_natAbs]

/-- `D` is not a perfect square (decidable form). -/
def NS (D : ℤ) : Prop := isq D * isq D ≠ D

instance (D : ℤ) : Decidable (NS D) := by unfold NS; infer_instance

lemma ns_iff {D : ℤ} (hD : 0 ≤ D) : NS D ↔ ∀ r : ℤ, r * r ≠ D := by
  constructor
  · intro h r hr
    apply h
    have : isq D = |r| := by rw [← hr, ← sq, isq_sq]
    rw [this, ← hr, ← sq, ← sq, sq_abs]
  · intro h; exact h _

lemma isq_sq_lt {D : ℤ} (hD : 0 ≤ D) (hns : ∀ r : ℤ, r * r ≠ D) : isq D ^ 2 < D :=
  lt_of_le_of_ne (isq_sq_le hD) (by rw [sq]; exact hns _)

/-! ### The step substitution `S_λ` and the two choices of `b'` -/

/-- `S_λ = (0 1; −1 λ)`. -/
def Sl (l : ℤ) : SL2 := ⟨!![0, 1; -1, l], by simp [Matrix.det_fin_two]⟩

/-- The representative of `−b (mod c)` in the window `[⌊√D⌋ − |c| + 1, ⌊√D⌋]`, i.e. in
`(√D − |c|, √D)` (the window of Lagarias (5.2)). -/
def winRep (D b c : ℤ) : ℤ := isq D - (isq D + b) % c

/-- The representative of `−b (mod c)` in `(−|c|/2, |c|/2]`. -/
def cenRep (b c : ℤ) : ℤ := if 2 * ((-b) % c) ≤ |c| then (-b) % c else (-b) % c - |c|

lemma dvd_winRep (D b c : ℤ) : c ∣ b + winRep D b c := by
  unfold winRep
  have := Int.mul_ediv_add_emod (isq D + b) c
  exact ⟨(isq D + b) / c, by linarith⟩

lemma dvd_cenRep (b c : ℤ) : c ∣ b + cenRep b c := by
  have h := Int.mul_ediv_add_emod (-b) c
  have h1 : c ∣ b + (-b) % c := ⟨-((-b) / c), by linarith⟩
  unfold cenRep
  split_ifs
  · exact h1
  · have : b + ((-b) % c - |c|) = (b + (-b) % c) - |c| := by ring
    rw [this]; exact dvd_sub h1 (self_dvd_abs c)

lemma winRep_bounds (D b : ℤ) {c : ℤ} (hc : c ≠ 0) :
    isq D - |c| + 1 ≤ winRep D b c ∧ winRep D b c ≤ isq D := by
  unfold winRep
  have h1 := Int.emod_nonneg (isq D + b) hc
  have h2 := Int.emod_lt (isq D + b) hc
  rw [← Int.abs_eq_natAbs] at h2
  constructor <;> omega

lemma cenRep_bound (b : ℤ) {c : ℤ} (hc : c ≠ 0) : 4 * cenRep b c ^ 2 ≤ c ^ 2 := by
  have h1 := Int.emod_nonneg (-b) hc
  have h2 := Int.emod_lt (-b) hc
  rw [← Int.abs_eq_natAbs] at h2
  have hc2 : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
  unfold cenRep
  split_ifs with h
  · rw [hc2]; nlinarith
  · rw [hc2]; nlinarith

/-- One step: `Q ↦ Q∘S_λ` with `λ := −(b + b')/c`, for a chosen `b' ≡ −b (mod c)`. -/
def stepWith (Q : Form) (b' : ℤ) : Form × SL2 :=
  let l := -(Q.b + b') / Q.c
  (Q.act (Sl l), Sl l)

lemma stepWith_spec (Q : Form) {b' : ℤ} (hc : Q.c ≠ 0) (hd : Q.c ∣ Q.b + b') :
    (stepWith Q b').1.a = Q.c ∧ (stepWith Q b').1.b = b' ∧
    (stepWith Q b').1.c * Q.c = b' ^ 2 - Q.det := by
  obtain ⟨t, ht⟩ := hd
  have hl : -(Q.b + b') / Q.c = -t := by
    rw [ht, ← mul_neg, Int.mul_ediv_cancel_left _ hc]
  have e1 : (stepWith Q b').1 = ⟨Q.c, -Q.b + Q.c * t, Q.a - 2 * Q.b * t + Q.c * t ^ 2⟩ := by
    simp only [stepWith, hl]; ext <;> simp [Form.act, Form.eval, Sl] <;> ring
  rw [e1]
  refine ⟨rfl, by simp only; linear_combination -ht, ?_⟩
  simp only [Form.det]
  linear_combination (-(Q.c * t - Q.b + b')) * ht

/-- The right neighbour of a form (Lagarias (5.1)–(5.2)): the new middle coefficient is the
representative of `−b (mod c)` in `(√D − |c|, √D)`. -/
def nbr (D : ℤ) (Q : Form) : Form × SL2 := stepWith Q (winRep D Q.b Q.c)

/-- The reduction step `ρ` of Lemma B3. -/
def rho (D : ℤ) (Q : Form) : Form × SL2 :=
  stepWith Q (if D < Q.c ^ 2 then cenRep Q.b Q.c else winRep D Q.b Q.c)

lemma c_ne_zero_of_det {D : ℤ} (hD : 0 ≤ D) (hns : ∀ r : ℤ, r * r ≠ D) {Q : Form}
    (hQ : Q.det = D) : Q.c ≠ 0 := by
  intro h; apply hns Q.b; rw [← hQ]; simp [Form.det, h, sq]

/-- `ρ` and the right neighbour preserve the determinant (they are `Q∘S` with `S ∈ SL(2, ℤ)`). -/
lemma det_rho (D : ℤ) (Q : Form) : (rho D Q).1.det = Q.det := Form.det_actSL _ _
lemma det_nbr (D : ℤ) (Q : Form) : (nbr D Q).1.det = Q.det := Form.det_actSL _ _

/-- The new form after a step with a `b'` from the window is reduced when `c² < D`
(Lemma B3(iii)); the same computation gives Lemma B4(i) for a reduced form. -/
lemma reduced_of_win {D : ℤ} (hD : 0 < D) (hns : ∀ r : ℤ, r * r ≠ D) {Q : Form}
    (hQ : Q.det = D) (hlt : Q.c ^ 2 < D) : Form.Reduced D (nbr D Q).1 := by
  have hc := c_ne_zero_of_det hD.le hns hQ
  obtain ⟨ha, hb, -⟩ := stepWith_spec Q hc (dvd_winRep D Q.b Q.c)
  have hw := winRep_bounds D Q.b hc
  have hs1 := isq_sq_lt hD.le hns
  have hs2 := lt_isq_succ_sq hD.le
  have hs0 := isq_nonneg D
  have hcs : |Q.c| ≤ isq D := by
    by_contra h; push Not at h
    have : (isq D + 1) ^ 2 ≤ Q.c ^ 2 := by rw [← sq_abs Q.c]; nlinarith
    linarith
  have hca : 0 < |Q.c| := abs_pos.2 hc
  unfold nbr Form.Reduced
  rw [ha, hb]
  set w := winRep D Q.b Q.c
  refine ⟨by linarith, by nlinarith, by nlinarith, ?_⟩
  by_cases h : |Q.c| ≤ w
  · exact Or.inl h
  · right; push Not at h; nlinarith

lemma reduced_rho_of_lt {D : ℤ} (hD : 0 < D) (hns : ∀ r : ℤ, r * r ≠ D) {Q : Form}
    (hQ : Q.det = D) (hlt : Q.c ^ 2 < D) : Form.Reduced D (rho D Q).1 := by
  have : rho D Q = nbr D Q := by
    unfold rho nbr; rw [if_neg (by linarith)]
  rw [this]; exact reduced_of_win hD hns hQ hlt

/-- Lemma B3: when `c² > D` the centered step strictly shrinks `|c|`. -/
lemma rho_c_lt {D : ℤ} (hD : 0 < D) (hns : ∀ r : ℤ, r * r ≠ D) {Q : Form}
    (hQ : Q.det = D) (hgt : D < Q.c ^ 2) : (rho D Q).1.c.natAbs < Q.c.natAbs := by
  have hc := c_ne_zero_of_det hD.le hns hQ
  have hrho : rho D Q = stepWith Q (cenRep Q.b Q.c) := by unfold rho; rw [if_pos hgt]
  obtain ⟨-, -, h3⟩ := stepWith_spec Q hc (dvd_cenRep Q.b Q.c)
  rw [hrho]
  have hb := cenRep_bound Q.b hc
  set c' := (stepWith Q (cenRep Q.b Q.c)).1.c
  set r := cenRep Q.b Q.c
  rw [hQ] at h3
  have hcq : 0 < Q.c ^ 2 := by positivity
  -- |c' c| = |r² − D| < c²
  have hlt : |c' * Q.c| < Q.c ^ 2 := by
    rw [h3, abs_lt]; constructor <;> nlinarith [sq_nonneg r]
  rw [abs_mul] at hlt
  have : |c'| < |Q.c| := by
    by_contra h; push Not at h
    have : |Q.c| * |Q.c| ≤ |c'| * |Q.c| := by gcongr
    rw [← sq, sq_abs] at this; linarith
  zify; exact this

/-- Lemma B3(i): if `3c² ≥ 4D` then `4|c'| ≤ 3|c|`. -/
lemma rho_B3i {D : ℤ} (hD : 0 < D) (hns : ∀ r : ℤ, r * r ≠ D) {Q : Form}
    (hQ : Q.det = D) (h : 4 * D ≤ 3 * Q.c ^ 2) : 4 * |(rho D Q).1.c| ≤ 3 * |Q.c| := by
  have hc := c_ne_zero_of_det hD.le hns hQ
  have hgt : D < Q.c ^ 2 := by nlinarith
  have hrho : rho D Q = stepWith Q (cenRep Q.b Q.c) := by unfold rho; rw [if_pos hgt]
  obtain ⟨-, -, h3⟩ := stepWith_spec Q hc (dvd_cenRep Q.b Q.c)
  rw [hrho]
  have hb := cenRep_bound Q.b hc
  set c' := (stepWith Q (cenRep Q.b Q.c)).1.c
  set r := cenRep Q.b Q.c
  rw [hQ] at h3
  have hle : 4 * |c' * Q.c| ≤ 3 * Q.c ^ 2 := by
    rw [h3]
    rcases abs_cases (r ^ 2 - D) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith [sq_nonneg r]
  rw [abs_mul, ← sq_abs Q.c] at hle
  have hca : 0 < |Q.c| := abs_pos.2 hc
  nlinarith

/-- Lemma B3(ii): if `D < c²` and `3c² < 4D` then `c'² < D`. -/
lemma rho_B3ii {D : ℤ} (hD : 0 < D) (hns : ∀ r : ℤ, r * r ≠ D) {Q : Form}
    (hQ : Q.det = D) (h1 : D < Q.c ^ 2) (h2 : 3 * Q.c ^ 2 < 4 * D) : (rho D Q).1.c ^ 2 < D := by
  have hc := c_ne_zero_of_det hD.le hns hQ
  have hrho : rho D Q = stepWith Q (cenRep Q.b Q.c) := by unfold rho; rw [if_pos h1]
  obtain ⟨-, -, h3⟩ := stepWith_spec Q hc (dvd_cenRep Q.b Q.c)
  rw [hrho]
  have hb := cenRep_bound Q.b hc
  set c' := (stepWith Q (cenRep Q.b Q.c)).1.c
  set r := cenRep Q.b Q.c
  rw [hQ] at h3
  -- 0 ≤ D − r² ≤ D, so (c' c)² ≤ D² < D c²
  have hr : r ^ 2 < D := by nlinarith
  have e : (c' * Q.c) ^ 2 ≤ D ^ 2 := by rw [h3]; nlinarith [sq_nonneg r]
  have : c' ^ 2 * Q.c ^ 2 < D * Q.c ^ 2 := by nlinarith
  exact lt_of_mul_lt_mul_right this (by positivity)

/-- The measure of the reduction: `0` on reduced forms, `|c| + 1` otherwise. -/
def rmeas (D : ℤ) (Q : Form) : ℕ := if Form.Reduced D Q then 0 else Q.c.natAbs + 1

lemma rmeas_rho {D : ℤ} (hD : 0 < D) (hns : ∀ r : ℤ, r * r ≠ D) {Q : Form}
    (hQ : Q.det = D) (hr : ¬ Form.Reduced D Q) : rmeas D (rho D Q).1 < rmeas D Q := by
  have hm : ∀ Q', rmeas D Q' ≤ Q'.c.natAbs + 1 := fun Q' => by unfold rmeas; split_ifs <;> omega
  unfold rmeas; rw [if_neg hr]
  rcases lt_trichotomy (Q.c ^ 2) D with h | h | h
  · rw [if_pos (reduced_rho_of_lt hD hns hQ h)]; omega
  · exact absurd (by rw [← h, sq]) (hns Q.c)
  · have := rho_c_lt hD hns hQ h
    have := hm (rho D Q).1
    unfold rmeas at this; omega

/-- `ρ*`: iterate `ρ` until the form is reduced; returns the reduced form and `S_Q` with
`Q∘S_Q = ρ*(Q)`. Termination by the measure `rmeas` (Lemma B3). -/
def rhoStar (D : ℤ) (Q : Form) : Form × SL2 :=
  if h : 0 < D ∧ NS D ∧ Q.det = D ∧ ¬ Form.Reduced D Q then
    let p := rho D Q
    let r := rhoStar D p.1
    (r.1, p.2 * r.2)
  else (Q, 1)
termination_by rmeas D Q
decreasing_by
  exact rmeas_rho h.1 ((ns_iff h.1.le).1 h.2.1) h.2.2.1 h.2.2.2

theorem rhoStar_spec {D : ℤ} (hD : 0 < D) (hns : ∀ r : ℤ, r * r ≠ D) :
    ∀ Q : Form, Q.det = D →
      Form.Reduced D (rhoStar D Q).1 ∧ Q.act (rhoStar D Q).2 = (rhoStar D Q).1 := by
  have hNS : NS D := (ns_iff hD.le).2 hns
  intro Q
  induction h : rmeas D Q using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    intro hQ
    rw [rhoStar]
    by_cases hr : Form.Reduced D Q
    · rw [dif_neg (by tauto)]
      exact ⟨hr, Form.act_one Q⟩
    · rw [dif_pos ⟨hD, hNS, hQ, hr⟩]
      have hlt := rmeas_rho hD hns hQ hr
      obtain ⟨h1, h2⟩ := ih _ (h ▸ hlt) (rho D Q).1 rfl (by rw [det_rho, hQ])
      refine ⟨h1, ?_⟩
      simp only
      rw [← Form.act_SL_mul]
      exact h2

/-! ### The principal cycle -/

/-- The identity form `I = [1, 0, −D]`. -/
def idForm (D : ℤ) : Form := ⟨1, 0, -D⟩

/-- The reduced identity form `Ĩ = [1, 2λ₀, λ₀² − D]`, `λ₀ = ⌊√D⌋`. -/
def tI (D : ℤ) : Form := ⟨1, isq D, isq D ^ 2 - D⟩

/-- `S* = (1 λ₀; 0 1)`. -/
def Sstar (D : ℤ) : SL2 := ⟨!![1, isq D; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma idForm_act_Sstar (D : ℤ) : (idForm D).act (Sstar D) = tI D := by
  ext <;> simp [idForm, tI, Sstar, Form.act, Form.eval] <;> ring

lemma tI_reduced {D : ℤ} (hD : 0 < D) (hns : ∀ r : ℤ, r * r ≠ D) : Form.Reduced D (tI D) := by
  have hs1 := isq_sq_lt hD.le hns
  have hs2 := lt_isq_succ_sq hD.le
  have hs0 := isq_nonneg D
  have hpos : 0 < isq D := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hs2; have : D ≤ 1 := by nlinarith
      exact hns 1 (by omega)
  unfold Form.Reduced tI
  simp only [abs_one]
  refine ⟨hpos, hs1, by nlinarith, Or.inl (by omega)⟩

/-- The loop of step 2a: right neighbours from `Q` with accumulated matrix `L`, stopping at
the first return to `Ĩ` (or when the fuel runs out). Entries are `(Q^{(j)}, L_j)`. -/
def cycleAux (D : ℤ) : ℕ → Form → SL2 → List (Form × SL2)
  | 0, _, _ => []
  | f + 1, Q, L =>
    let p := nbr D Q
    if p.1 = tI D then [(p.1, L * p.2)] else (p.1, L * p.2) :: cycleAux D f p.1 (L * p.2)

/-- The fuel: more than the number of reduced forms of determinant `D` (`cycle_closes`). -/
def fuel (D : ℤ) : ℕ := 8 * D.toNat + 8

/-- The principal cycle `[(Q^{(1)}, L_1), …, (Q^{(2p)}, L_{2p})]`. -/
def cycle (D : ℤ) : List (Form × SL2) := cycleAux D (fuel D) (tI D) 1

/-- The fundamental automorph `U = L_{2p}`. -/
def Umat (D : ℤ) : SL2 := ((cycle D).getLast?.map Prod.snd).getD 1

lemma cycleAux_act (D : ℤ) : ∀ (f : ℕ) (Q : Form) (L : SL2), (tI D).act L = Q →
    ∀ e ∈ cycleAux D f Q L, (tI D).act e.2 = e.1
  | 0, _, _, _, e, he => by simp [cycleAux] at he
  | f + 1, Q, L, hL, e, he => by
    have hstep : (tI D).act ↑(L * (nbr D Q).2) = (nbr D Q).1 := by
      rw [← Form.act_SL_mul, hL]; rfl
    simp only [cycleAux] at he
    split_ifs at he with h
    · simp at he; subst he; exact hstep
    · simp only [List.mem_cons] at he
      rcases he with he | he
      · subst he; exact hstep
      · exact cycleAux_act D f _ _ hstep e he

lemma cycleAux_last (D : ℤ) : ∀ (f : ℕ) (Q : Form) (L : SL2) (e : Form × SL2),
    e ∈ cycleAux D f Q L → e.1 = tI D → (cycleAux D f Q L).getLast? = some e
  | 0, _, _, e, he, _ => by simp [cycleAux] at he
  | f + 1, Q, L, e, he, he1 => by
    simp only [cycleAux] at he ⊢
    split_ifs at he ⊢ with h
    · simp at he; subst he; simp
    · simp only [List.mem_cons] at he
      rcases he with he | he
      · subst he; exact absurd he1 h
      · have := cycleAux_last D f _ _ e he he1
        rw [List.getLast?_cons, this]; rfl

lemma act_cycle {D : ℤ} : ∀ e ∈ cycle D, (tI D).act e.2 = e.1 :=
  cycleAux_act D _ _ _ (by simp [Form.act_one])

/-- If `Ĩ` occurs in the cycle, then `Ĩ∘U = Ĩ`. -/
lemma tI_act_U {D : ℤ} (h : ∃ e ∈ cycle D, e.1 = tI D) : (tI D).act (Umat D) = tI D := by
  obtain ⟨e, he, he1⟩ := h
  have hl := cycleAux_last D _ _ _ e he he1
  have : Umat D = e.2 := by
    unfold Umat; unfold cycle at hl ⊢; rw [hl]; rfl
  rw [this, act_cycle e he, he1]

lemma act_zpow_of_fix {Q : Form} {U : SL2} (h : Q.act U = Q) (k : ℤ) : Q.act ↑(U ^ k) = Q := by
  have hinv : Q.act ↑(U⁻¹) = Q := by
    conv_lhs => rw [← h]
    rw [Form.act_SL_mul, mul_inv_cancel]; simp [Form.act_one]
  induction k using Int.induction_on with
  | zero => simp [Form.act_one]
  | succ n ih => rw [_root_.zpow_add_one, ← Form.act_SL_mul, ih, h]
  | pred n ih => rw [_root_.zpow_sub_one, ← Form.act_SL_mul, ih, hinv]

/-- **(G) Gauss's theorem** (Lagarias, arXiv math/0611209v2, Proposition 5.1), over the computed
principal cycle: if `Ĩ ∼ Q` via `T` with `Q` reduced, then `Q = Q^{(j)}` for some entry of the
cycle and `T = ± U^k L_j` for some `k ∈ ℤ`. A named hypothesis, not proved here. -/
def GaussCycle : Prop :=
  ∀ D : ℤ, 0 < D → (∀ r : ℤ, r * r ≠ D) →
    ∀ (T : SL2) (Q : Form), Form.Reduced D Q → (tI D).act T = Q →
      ∃ e ∈ cycle D, ∃ k : ℤ, Q = e.1 ∧ (T = Umat D ^ k * e.2 ∨ T = -(Umat D ^ k * e.2))

lemma GaussCycle.tI_mem (hG : GaussCycle) {D : ℤ} (hD : 0 < D) (hns : ∀ r : ℤ, r * r ≠ D) :
    ∃ e ∈ cycle D, e.1 = tI D := by
  obtain ⟨e, he, -, h1, -⟩ := hG D hD hns 1 (tI D) (tI_reduced hD hns) (by simp [Form.act_one])
  exact ⟨e, he, h1.symm⟩



/-! ### Lemma B2 -/

/-- `Q_n = [m, 2n, (n² − D)/m]`. -/
def Qn (D m n : ℤ) : Form := ⟨m, n, (n ^ 2 - D) / m⟩

lemma Qn_det {D m n : ℤ} (hm : m ∣ n ^ 2 - D) : (Qn D m n).det = D := by
  simp only [Qn, Form.det]; rw [Int.mul_ediv_cancel' hm]; ring

/-- `S* U^k L S⁻¹`. -/
def orbMat (D k : ℤ) (L S : SL2) : SL2 := Sstar D * (Umat D ^ k * L) * S⁻¹

lemma act_coe_mul (Q : Form) (S T : SL2) : Q.act ↑(S * T) = (Q.act S).act T :=
  (Form.act_SL_mul Q S T).symm

lemma idForm_act_a (D : ℤ) (T : SL2) :
    ((idForm D).act T).a = (T : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ^ 2 -
      D * (T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ^ 2 := by
  simp [idForm, Form.act, Form.eval]; ring

lemma act_shear (F : Form) (t : ℤ) :
    F.act !![1, t; 0, 1] = ⟨F.a, F.a * t + F.b, F.a * t ^ 2 + 2 * F.b * t + F.c⟩ := by
  ext <;> simp [Form.act, Form.eval] <;> ring

lemma idForm_act_orbMat (hG : GaussCycle) {D : ℤ} (hD : 0 < D) (hns : ∀ r : ℤ, r * r ≠ D)
    {m n : ℤ} (hmn : m ∣ n ^ 2 - D) {e : Form × SL2} (he : e ∈ cycle D)
    (he1 : e.1 = (rhoStar D (Qn D m n)).1) (k : ℤ) :
    (idForm D).act (orbMat D k e.2 (rhoStar D (Qn D m n)).2) = Qn D m n := by
  have hU := tI_act_U (hG.tI_mem hD hns)
  have hspec := (rhoStar_spec hD hns (Qn D m n) (Qn_det hmn)).2
  unfold orbMat
  rw [act_coe_mul, act_coe_mul, idForm_act_Sstar, act_coe_mul, act_zpow_of_fix hU,
    act_cycle e he, he1, ← hspec, ← act_coe_mul, mul_inv_cancel]
  simp [Form.act_one]

/-- **Lemma B2.** Under (G): the solutions of `X² − DY² = K` (`D > 0` not a square, `K ≠ 0`)
are exactly the points `± g · S* U^k L_j S_n⁻¹ e₁` with `g ≥ 1`, `g² ∣ K`, `m = K/g²`,
`0 ≤ n < |m|`, `m ∣ n² − D`, and `ρ*(Q_n) = Q^{(j)}` in the principal cycle. -/
theorem lemmaB2 (hG : GaussCycle) {D K : ℤ} (hD : 0 < D) (hns : ∀ r : ℤ, r * r ≠ D) (hK : K ≠ 0)
    (X Y : ℤ) :
    X ^ 2 - D * Y ^ 2 = K ↔
      ∃ g : ℤ, 1 ≤ g ∧ g ^ 2 ∣ K ∧ ∃ n : ℤ, 0 ≤ n ∧ n < |K / g ^ 2| ∧ K / g ^ 2 ∣ n ^ 2 - D ∧
        ∃ e ∈ cycle D, e.1 = (rhoStar D (Qn D (K / g ^ 2) n)).1 ∧ ∃ k : ℤ, ∃ T : SL2,
          (T = orbMat D k e.2 (rhoStar D (Qn D (K / g ^ 2) n)).2 ∨
            T = -orbMat D k e.2 (rhoStar D (Qn D (K / g ^ 2) n)).2) ∧
          X = g * (T : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ∧ Y = g * (T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
  constructor
  · intro hXY
    have hXY0 : X ≠ 0 ∨ Y ≠ 0 := by
      by_contra h; push Not at h; rw [h.1, h.2] at hXY; apply hK; rw [← hXY]; ring
    have hg0 : (0 : ℤ) < (Int.gcd X Y : ℤ) := by exact_mod_cast Int.gcd_pos_iff.2 hXY0
    obtain ⟨x₁, hx⟩ := Int.gcd_dvd_left X Y
    obtain ⟨y₁, hy⟩ := Int.gcd_dvd_right X Y
    have hbez := Int.gcd_eq_gcd_ab X Y
    generalize Int.gcdA X Y = a at hbez
    generalize Int.gcdB X Y = b at hbez
    generalize (Int.gcd X Y : ℤ) = g at hg0 hx hy hbez
    subst hx hy
    have h1 : x₁ * a + y₁ * b = 1 := by
      have : g * (x₁ * a + y₁ * b) = g * 1 := by linear_combination -hbez
      exact mul_left_cancel₀ hg0.ne' this
    let T₀ : SL2 := ⟨!![x₁, -b; y₁, a], by simp [Matrix.det_fin_two]; linarith⟩
    set m := x₁ ^ 2 - D * y₁ ^ 2 with hm
    have hKm' : K = g ^ 2 * m := by rw [← hXY, hm]; ring
    have hm0 : m ≠ 0 := by rintro h; rw [h, mul_zero] at hKm'; exact hK hKm'
    have hKm : K / g ^ 2 = m := by rw [hKm']; exact Int.mul_ediv_cancel_left _ (by positivity)
    set F₀ := (idForm D).act T₀ with hF₀
    have hF0a : F₀.a = m := by simp [hF₀, T₀, idForm, Form.act, Form.eval, hm]; ring
    let E : SL2 := ⟨!![1, -(F₀.b / m); 0, 1], by simp [Matrix.det_fin_two]⟩
    set T₁ := T₀ * E with hT₁
    set F := (idForm D).act T₁ with hF
    have hFeq : F = F₀.act !![1, -(F₀.b / m); 0, 1] := by rw [hF, hT₁, act_coe_mul]
    have hFa : F.a = m := by rw [hFeq, act_shear]; exact hF0a
    set n := F₀.b % m with hn
    have hFb : F.b = n := by rw [hFeq, act_shear, hn, Int.emod_def]; simp only [hF0a]; ring
    have hdet : F.det = D := by rw [hF, Form.det_actSL]; simp [idForm, Form.det]
    have hFc : m * F.c = n ^ 2 - D := by
      have := hdet; simp only [Form.det] at this; rw [hFa, hFb] at this; linarith
    have hmn : m ∣ n ^ 2 - D := ⟨F.c, hFc.symm⟩
    have hFQ : F = Qn D m n := by
      ext
      · exact hFa
      · exact hFb
      · exact Int.eq_ediv_of_mul_eq_right hm0 hFc
    set T := (Sstar D)⁻¹ * T₁ with hT
    have hTI : (tI D).act T = Qn D m n := by
      rw [← idForm_act_Sstar, Form.act_SL_mul, hT, mul_inv_cancel_left, ← hF, hFQ]
    obtain ⟨hred, hact⟩ := rhoStar_spec hD hns (Qn D m n) (Qn_det hmn)
    have hT' : (tI D).act ↑(T * (rhoStar D (Qn D m n)).2) = (rhoStar D (Qn D m n)).1 := by
      rw [act_coe_mul, hTI, hact]
    obtain ⟨e, he, k, he1, hsign⟩ := hG D hD hns _ _ hred hT'
    have hT1 : T₁ = Sstar D * (T * (rhoStar D (Qn D m n)).2) * (rhoStar D (Qn D m n)).2⁻¹ := by
      rw [hT]; group
    refine ⟨g, by omega, ⟨m, hKm'⟩, ?_⟩
    rw [hKm]
    refine ⟨n, Int.emod_nonneg _ hm0, ?_, hmn, e, he, he1.symm, k, T₁, ?_, ?_, ?_⟩
    · have := Int.emod_lt F₀.b hm0
      rw [Int.abs_eq_natAbs]; exact this
    · rcases hsign with h | h
      · left; rw [hT1, h]; rfl
      · right; rw [hT1, h]; simp [orbMat, mul_assoc]
    · show g * x₁ = g * ((T₀ : Matrix (Fin 2) (Fin 2) ℤ) * (E : Matrix (Fin 2) (Fin 2) ℤ)) 0 0
      simp [T₀, E, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply, Fin.sum_univ_two]
    · show g * y₁ = g * ((T₀ : Matrix (Fin 2) (Fin 2) ℤ) * (E : Matrix (Fin 2) (Fin 2) ℤ)) 1 0
      simp [T₀, E, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨g, hg1, hgK, n, hn0, hnm, hmn, e, he, he1, k, T, hT, hX, hY⟩
    have hKm : K = g ^ 2 * (K / g ^ 2) := (Int.mul_ediv_cancel' hgK).symm
    have hact : (idForm D).act T = Qn D (K / g ^ 2) n := by
      rcases hT with h | h
      · rw [h]; exact idForm_act_orbMat hG hD hns hmn he he1 k
      · rw [h, Form.act_SL_neg]; exact idForm_act_orbMat hG hD hns hmn he he1 k
    have ha := congrArg Form.a hact
    rw [idForm_act_a] at ha
    simp only [Qn] at ha
    rw [hX, hY]
    conv_rhs => rw [hKm, ← ha]
    ring

/-! ### Lemma B5 -/

section B5

variable {n : ℕ} [NeZero n]

open Classical in
/-- A fixed element of `SL(2, ℤ/n)` with first column `(a, c)`, if there is one. -/
noncomputable def colRep (a c : ZMod n) : SpecialLinearGroup (Fin 2) (ZMod n) :=
  if h : ∃ N : SpecialLinearGroup (Fin 2) (ZMod n),
      (N : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0 = a ∧ (N : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0 = c
  then h.choose else 1

lemma inv_mul_same_col (N M : SpecialLinearGroup (Fin 2) (ZMod n))
    (h0 : (N : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0 = (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0)
    (h1 : (N : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0 = (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0) :
    ((N⁻¹ * M : SpecialLinearGroup (Fin 2) (ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) =
      !![1, ((N⁻¹ * M : SpecialLinearGroup (Fin 2) (ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 1;
        0, 1] := by
  have hN := N.2
  have hM := M.2
  rw [Matrix.det_fin_two] at hN hM
  have hM' : (N : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0 * (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 1 * (N : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0 = 1 := by
    rw [h0, h1]; exact hM
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, ← h0, ← h1] <;>
    first | linear_combination hN | linear_combination hM' | ring

/-- `|SL(2, ℤ/n)| ≤ n³`. -/
theorem card_SL2_le : Fintype.card (SpecialLinearGroup (Fin 2) (ZMod n)) ≤ n ^ 3 := by
  classical
  let f : SpecialLinearGroup (Fin 2) (ZMod n) → ZMod n × ZMod n × ZMod n := fun M =>
    ((M : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0, (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0,
      (((colRep ((M : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0)
        ((M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0))⁻¹ * M : SpecialLinearGroup (Fin 2) (ZMod n)) :
          Matrix (Fin 2) (Fin 2) (ZMod n)) 0 1)
  have hrep : ∀ M : SpecialLinearGroup (Fin 2) (ZMod n),
      ((colRep ((M : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0) ((M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0) :
        SpecialLinearGroup (Fin 2) (ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0 =
          (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0 ∧
      ((colRep ((M : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0) ((M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0) :
        SpecialLinearGroup (Fin 2) (ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0 =
          (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0 := by
    intro M
    unfold colRep
    rw [dif_pos ⟨M, rfl, rfl⟩]
    exact Exists.choose_spec (p := fun N : SpecialLinearGroup (Fin 2) (ZMod n) =>
      (N : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0 = (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0 ∧
      (N : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0 = (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0) _
  have hf : Function.Injective f := by
    intro M M' h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    rw [← h0, ← h1] at h2
    set N := colRep ((M : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0)
      ((M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0)
    have e1 := inv_mul_same_col N M (hrep M).1 (hrep M).2
    have e2 := inv_mul_same_col N M' ((hrep M).1.trans h0) ((hrep M).2.trans h1)
    have key : N⁻¹ * M = N⁻¹ * M' := by
      apply Subtype.ext
      change ((N⁻¹ * M : SpecialLinearGroup (Fin 2) (ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) =
        ((N⁻¹ * M' : SpecialLinearGroup (Fin 2) (ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n))
      rw [e1, e2, h2]
    exact mul_left_cancel key
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, ZMod.card] at this
  calc _ ≤ n * (n * n) := this
    _ = n ^ 3 := by ring

/-- **Lemma B5.** For `U ∈ SL(2, ℤ/n)`, `ω := ord(U)` satisfies `1 ≤ ω ≤ n³`, `U^ω = 1`, and every
power `U^k` (`k ∈ ℤ`) equals some `U^j` with `0 ≤ j < ω`. -/
theorem lemmaB5 (U : SpecialLinearGroup (Fin 2) (ZMod n)) :
    1 ≤ orderOf U ∧ orderOf U ≤ n ^ 3 ∧ U ^ orderOf U = 1 ∧
      ∀ k : ℤ, ∃ j < orderOf U, U ^ k = U ^ j := by
  have hpos : 0 < orderOf U := orderOf_pos U
  refine ⟨hpos, orderOf_le_card_univ.trans card_SL2_le, pow_orderOf_eq_one U, fun k => ?_⟩
  have hω : (0 : ℤ) < orderOf U := by exact_mod_cast hpos
  refine ⟨(k % (orderOf U : ℤ)).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos k hω; omega
  · rw [zpow_eq_zpow_emod' k (pow_orderOf_eq_one U), ← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ hω.ne')]

end B5

/-! ### Lemma B1 -/

lemma modEq_abs_iff {a b n : ℤ} : a ≡ b [ZMOD |n|] ↔ a ≡ b [ZMOD n] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, abs_dvd]

/-- **Lemma B1.** With `Δ = β² − 4αγ`, `α ≠ 0`: `αu² + βuv + γv² = k` has a solution with
`(u, v) ≡ (u₀, v₀) (mod M)` iff `X² − ΔY² = 4αk` has one with `Y ≡ v₀ (mod M)` and
`X − βY ≡ 2αu₀ (mod 2αM)` (via `(X, Y) = (2αu + βv, v)`). -/
theorem lemmaB1 {α β γ k M u0 v0 : ℤ} (hα : α ≠ 0) :
    (∃ u v : ℤ, α * u ^ 2 + β * u * v + γ * v ^ 2 = k ∧ u ≡ u0 [ZMOD M] ∧ v ≡ v0 [ZMOD M]) ↔
      ∃ X Y : ℤ, X ^ 2 - (β ^ 2 - 4 * α * γ) * Y ^ 2 = 4 * α * k ∧ Y ≡ v0 [ZMOD M] ∧
        X - β * Y ≡ 2 * α * u0 [ZMOD 2 * α * M] := by
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
  constructor
  · rintro ⟨u, v, hN, hu, hv⟩
    refine ⟨2 * α * u + β * v, v, by linear_combination 4 * α * hN, hv, ?_⟩
    rw [Int.modEq_iff_dvd] at hu ⊢
    have : 2 * α * u0 - (2 * α * u + β * v - β * v) = 2 * α * (u0 - u) := by ring
    rw [this]; exact mul_dvd_mul_left _ hu
  · rintro ⟨X, Y, hXY, hY, hX⟩
    rw [Int.modEq_iff_dvd] at hX
    have hd : 2 * α ∣ X - β * Y := by
      have h1 : 2 * α ∣ 2 * α * u0 - (X - β * Y) := (dvd_mul_right _ M).trans hX
      have h2 := dvd_sub (dvd_mul_right (2 * α) u0) h1
      simpa using h2
    obtain ⟨u, hu⟩ := hd
    refine ⟨u, Y, ?_, ?_, hY⟩
    · have : 4 * α * (α * u ^ 2 + β * u * Y + γ * Y ^ 2) = 4 * α * k := by
        have hX' : X = 2 * α * u + β * Y := by linarith
        rw [← hXY, hX']; ring
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hα) this
    · rw [Int.modEq_iff_dvd]
      have : 2 * α * u0 - (X - β * Y) = 2 * α * (u0 - u) := by rw [hu]; ring
      rw [this] at hX
      exact (mul_dvd_mul_iff_left h2α).1 hX

/-! ### The procedure `Dec` -/

/-- Step 1 (`Δ < 0`), one root: `u = (−βv + r)/(2α)` if integral, and the congruences. -/
def tryU (α β M u0 v0 v r : ℤ) : Bool :=
  decide (2 * α ∣ -β * v + r) && decide ((-β * v + r) / (2 * α) ≡ u0 [ZMOD M]) &&
    decide (v ≡ v0 [ZMOD M])

/-- Step 1 (`Δ < 0`): `|v| ≤ |α| + |k|`; for each `v`, `r² = Δv² + 4αk` and `u = (−βv ± r)/(2α)`. -/
def decNeg (α β γ k M u0 v0 : ℤ) : Bool :=
  (List.range (2 * (|α| + |k|).toNat + 1)).any fun i =>
    let v : ℤ := (i : ℤ) - (|α| + |k|)
    let R := (β ^ 2 - 4 * α * γ) * v ^ 2 + 4 * α * k
    decide (0 ≤ R) && decide (isq R * isq R = R) &&
      (tryU α β M u0 v0 v (isq R) || tryU α β M u0 v0 v (-isq R))

/-- Membership of a residue pair `(ξ, η) ∈ (ℤ/N)²` in the set `C` of Lemma B1. -/
def testC (N : ℕ) (β M u0 v0 α : ℤ) (ξ η : ZMod N) : Bool :=
  decide ((η.val : ℤ) ≡ v0 [ZMOD M]) && decide ((ξ.val : ℤ) - β * (η.val : ℤ) ≡ 2 * α * u0 [ZMOD N])

/-- Reduction modulo `N` on `SL(2, ℤ)`. -/
def phi (N : ℕ) : SL2 →* SpecialLinearGroup (Fin 2) (ZMod N) :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod N))

/-- Step 2c, inner loop: `W_k = Ū^k A` for `0 ≤ k < ω`; test `± g · (S̄* W_k) e₁ ∈ C`. -/
def orbitHit (N : ℕ) (g β M u0 v0 α : ℤ) (Ss Ub A : SpecialLinearGroup (Fin 2) (ZMod N)) (ω : ℕ) :
    Bool :=
  (List.iterate (fun W => Ub * W) A ω).any fun W =>
    testC N β M u0 v0 α ((g : ZMod N) * ((Ss * W : SpecialLinearGroup (Fin 2) (ZMod N)) :
        Matrix (Fin 2) (Fin 2) (ZMod N)) 0 0)
      ((g : ZMod N) * ((Ss * W : SpecialLinearGroup (Fin 2) (ZMod N)) :
        Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0) ||
    testC N β M u0 v0 α (((-g : ℤ) : ZMod N) * ((Ss * W : SpecialLinearGroup (Fin 2) (ZMod N)) :
        Matrix (Fin 2) (Fin 2) (ZMod N)) 0 0)
      (((-g : ℤ) : ZMod N) * ((Ss * W : SpecialLinearGroup (Fin 2) (ZMod N)) :
        Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0)

/-- The loop of step 2b: with `w = u^i`, return the first `i' ≥ i` with `u^{i'} = 1`, trying at most
`f` values (`1` if the fuel runs out). -/
def ordLoop {G : Type*} [Monoid G] [DecidableEq G] (u : G) : ℕ → ℕ → G → ℕ
  | 0, _, _ => 1
  | f + 1, i, w => if w = 1 then i else ordLoop u f (i + 1) (u * w)

/-- Step 2b: the least `ω ∈ [1, B]` with `u^ω = 1` (`1` if there is none). -/
def ordSearch {G : Type*} [Monoid G] [DecidableEq G] (u : G) (B : ℕ) : ℕ := ordLoop u B 1 u

/-- The `g ≥ 1` with `g² ∣ K` (`g ≤ ⌊√|K|⌋`). -/
def gList (K : ℤ) : List ℤ :=
  ((List.range (isq |K|).toNat).map fun i : ℕ => (i : ℤ) + 1).filter fun g => decide (g ^ 2 ∣ K)

/-- The `n ∈ [0, |m|)` with `m ∣ n² − D`. -/
def nList (D m : ℤ) : List ℤ :=
  ((List.range m.natAbs).map fun i : ℕ => (i : ℤ)).filter fun n => decide (m ∣ n ^ 2 - D)

/-- Step 2 (`Δ = D > 0`), modulo `N = M'`. -/
def decPosCore (N : ℕ) (α β k M u0 v0 D : ℤ) : Bool :=
  let K := 4 * α * k
  let cyc := cycle D
  let Ub := phi N (Umat D)
  let ω := ordSearch Ub (N ^ 3)
  let Ss := phi N (Sstar D)
  (gList K).any fun g =>
    (nList D (K / g ^ 2)).any fun n =>
      let r := rhoStar D (Qn D (K / g ^ 2) n)
      cyc.any fun e => decide (e.1 = r.1) && orbitHit N g β M u0 v0 α Ss Ub (phi N (e.2 * r.2⁻¹)) ω

/-- Step 2 with `M' = 2|α||M|`. -/
def decPos (α β k M u0 v0 D : ℤ) : Bool := decPosCore (2 * |α| * |M|).toNat α β k M u0 v0 D

/-- **The procedure `Dec(N, k, M, u₀, v₀)`** for `N = αu² + βuv + γv²` (Theorem B). -/
def Dec (α β γ k M u0 v0 : ℤ) : Bool :=
  if β ^ 2 - 4 * α * γ < 0 then decNeg α β γ k M u0 v0
  else decPos α β k M u0 v0 (β ^ 2 - 4 * α * γ)

/-! ### Correctness -/

lemma decNeg_iff {α β γ k M u0 v0 : ℤ} (hα : α ≠ 0) (hΔ : β ^ 2 - 4 * α * γ < 0) :
    decNeg α β γ k M u0 v0 = true ↔
      ∃ u v : ℤ, α * u ^ 2 + β * u * v + γ * v ^ 2 = k ∧ u ≡ u0 [ZMOD M] ∧ v ≡ v0 [ZMOD M] := by
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
  have h4α : 4 * α ≠ 0 := mul_ne_zero (by norm_num) hα
  -- a root `r'` with `r'² = Δv² + 4αk` gives a solution
  have sol : ∀ v r' : ℤ, r' * r' = (β ^ 2 - 4 * α * γ) * v ^ 2 + 4 * α * k →
      tryU α β M u0 v0 v r' = true →
      ∃ u v : ℤ, α * u ^ 2 + β * u * v + γ * v ^ 2 = k ∧ u ≡ u0 [ZMOD M] ∧ v ≡ v0 [ZMOD M] := by
    intro v r' hr ht
    simp only [tryU, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hd, hu⟩, hv⟩ := ht
    set u := (-β * v + r') / (2 * α)
    have hu' : 2 * α * u + β * v = r' := by
      have := Int.mul_ediv_cancel' hd; linarith
    refine ⟨u, v, ?_, hu, hv⟩
    have : 4 * α * (α * u ^ 2 + β * u * v + γ * v ^ 2) = 4 * α * k := by
      linear_combination (2 * α * u + β * v + r') * hu' + hr
    exact mul_left_cancel₀ h4α this
  unfold decNeg
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, -, ⟨-, hsq⟩, ht | ht⟩
    · exact sol _ _ hsq ht
    · exact sol _ _ (by rw [neg_mul_neg]; exact hsq) ht
  · rintro ⟨u, v, hN, hu, hv⟩
    set X := 2 * α * u + β * v
    have hX : X ^ 2 = (β ^ 2 - 4 * α * γ) * v ^ 2 + 4 * α * k := by
      simp only [X]; linear_combination 4 * α * hN
    have hak : 4 * (α * k) ≤ (|α| + |k|) ^ 2 := by
      have h1 : α * k ≤ |α| * |k| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [sq_nonneg (|α| - |k|)]
    have hvB : v ^ 2 ≤ (|α| + |k|) ^ 2 := by
      have : 0 ≤ (-(β ^ 2 - 4 * α * γ) - 1) * v ^ 2 := mul_nonneg (by omega) (sq_nonneg v)
      nlinarith [sq_nonneg X]
    have hB0 : 0 ≤ |α| + |k| := by positivity
    have hv1 : v ≤ |α| + |k| := by nlinarith
    have hv2 : -(|α| + |k|) ≤ v := by nlinarith
    refine ⟨(v + (|α| + |k|)).toNat, by omega, ?_⟩
    have hvi : (((v + (|α| + |k|)).toNat : ℕ) : ℤ) - (|α| + |k|) = v := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [hvi, ← hX, isq_sq]
    refine ⟨⟨sq_nonneg X, by rw [abs_mul_abs_self, sq]⟩, ?_⟩
    have hgood : tryU α β M u0 v0 v X = true := by
      have e : -β * v + X = 2 * α * u := by simp only [X]; ring
      simp only [tryU, Bool.and_eq_true, decide_eq_true_eq, e]
      exact ⟨⟨dvd_mul_right _ _, by rw [Int.mul_ediv_cancel_left _ h2α]; exact hu⟩, hv⟩
    rcases abs_choice X with h | h
    · left; rw [h]; exact hgood
    · right; rw [h, neg_neg]; exact hgood

lemma iterate_mul {G : Type*} [Monoid G] (u a : G) (i : ℕ) : (fun w => u * w)^[i] a = u ^ i * a := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]

lemma orbitHit_iff {N : ℕ} {g β M u0 v0 α : ℤ} {Ss Ub A : SpecialLinearGroup (Fin 2) (ZMod N)}
    {ω : ℕ} :
    orbitHit N g β M u0 v0 α Ss Ub A ω = true ↔ ∃ i < ω,
      testC N β M u0 v0 α ((g : ZMod N) * ((Ss * (Ub ^ i * A) : SpecialLinearGroup (Fin 2) (ZMod N)) :
          Matrix (Fin 2) (Fin 2) (ZMod N)) 0 0)
        ((g : ZMod N) * ((Ss * (Ub ^ i * A) : SpecialLinearGroup (Fin 2) (ZMod N)) :
          Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0) = true ∨
      testC N β M u0 v0 α (((-g : ℤ) : ZMod N) * ((Ss * (Ub ^ i * A) :
          SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 0)
        (((-g : ℤ) : ZMod N) * ((Ss * (Ub ^ i * A) : SpecialLinearGroup (Fin 2) (ZMod N)) :
          Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0) = true := by
  simp only [orbitHit, List.any_eq_true, List.mem_iterate, Bool.or_eq_true]
  constructor
  · rintro ⟨W, ⟨i, hi, rfl⟩, h⟩
    rw [iterate_mul] at h
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by rw [iterate_mul]; exact h⟩

lemma ordLoop_spec {G : Type*} [Monoid G] [DecidableEq G] (u : G) :
    ∀ (f i : ℕ) (w : G), 1 ≤ i → w = u ^ i → (∃ j, i ≤ j ∧ j < i + f ∧ u ^ j = 1) →
      1 ≤ ordLoop u f i w ∧ u ^ ordLoop u f i w = 1
  | 0, _, _, _, _, ⟨_, h1, h2, _⟩ => by omega
  | f + 1, i, w, hi, hw, ⟨j, h1, h2, hj⟩ => by
    simp only [ordLoop]
    split_ifs with h
    · exact ⟨hi, by rw [← hw]; exact h⟩
    · refine ordLoop_spec u f (i + 1) (u * w) (by omega) (by rw [hw, pow_succ']) ⟨j, ?_, by omega, hj⟩
      rcases h1.lt_or_eq with h1 | h1
      · omega
      · exfalso; apply h; rw [hw, h1, hj]

lemma ordSearch_spec {G : Type*} [Monoid G] [DecidableEq G] (u : G) (B : ℕ)
    (h : ∃ j, 1 ≤ j ∧ j ≤ B ∧ u ^ j = 1) : 1 ≤ ordSearch u B ∧ u ^ ordSearch u B = 1 := by
  obtain ⟨j, h1, h2, hj⟩ := h
  exact ordLoop_spec u B 1 u le_rfl (pow_one u).symm ⟨j, h1, by omega, hj⟩

lemma mem_gList {K g : ℤ} : g ∈ gList K ↔ 1 ≤ g ∧ g ≤ isq |K| ∧ g ^ 2 ∣ K := by
  unfold gList
  rw [List.mem_filter, List.mem_map]
  simp only [decide_eq_true_eq]
  have h0 := isq_nonneg |K|
  have h0' := Int.toNat_of_nonneg h0
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hd⟩
    rw [List.mem_range] at hi
    have : (i : ℤ) < ((isq |K|).toNat : ℤ) := by exact_mod_cast hi
    exact ⟨by omega, by omega, hd⟩
  · rintro ⟨h1, h2, hd⟩
    refine ⟨⟨(g - 1).toNat, List.mem_range.2 ?_, by omega⟩, hd⟩
    have : ((g - 1).toNat : ℤ) < ((isq |K|).toNat : ℤ) := by omega
    exact_mod_cast this

lemma mem_nList {D m n : ℤ} : n ∈ nList D m ↔ 0 ≤ n ∧ n < |m| ∧ m ∣ n ^ 2 - D := by
  unfold nList
  rw [List.mem_filter, List.mem_map]
  simp only [decide_eq_true_eq]
  rw [Int.abs_eq_natAbs]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hd⟩
    rw [List.mem_range] at hi
    have : (i : ℤ) < (m.natAbs : ℤ) := by exact_mod_cast hi
    exact ⟨by omega, this, hd⟩
  · rintro ⟨h1, h2, hd⟩
    refine ⟨⟨n.toNat, List.mem_range.2 ?_, by omega⟩, hd⟩
    have : (n.toNat : ℤ) < (m.natAbs : ℤ) := by omega
    exact_mod_cast this

lemma testC_iff {N : ℕ} [NeZero N] {α β M u0 v0 : ℤ} (hN : (N : ℤ) = |2 * α * M|) (X Y : ℤ) :
    testC N β M u0 v0 α (X : ZMod N) (Y : ZMod N) = true ↔
      Y ≡ v0 [ZMOD M] ∧ X - β * Y ≡ 2 * α * u0 [ZMOD 2 * α * M] := by
  simp only [testC, Bool.and_eq_true, decide_eq_true_eq, ZMod.val_intCast]
  have hMN : M ∣ (N : ℤ) := by
    rw [hN]; exact (dvd_mul_left M (2 * α)).trans (self_dvd_abs _)
  have hY : Y % (N : ℤ) ≡ Y [ZMOD M] := (Int.mod_modEq Y N).of_dvd hMN
  have hXY : X % (N : ℤ) - β * (Y % (N : ℤ)) ≡ X - β * Y [ZMOD N] :=
    (Int.mod_modEq X N).sub ((Int.mod_modEq Y N).mul_left β)
  rw [hN] at hXY hY ⊢
  rw [modEq_abs_iff] at hXY ⊢
  exact and_congr ⟨fun h => hY.symm.trans h, fun h => hY.trans h⟩
    ⟨fun h => hXY.symm.trans h, fun h => hXY.trans h⟩

lemma phi_entry (N : ℕ) (c : ℤ) (T : SL2) (i j : Fin 2) :
    (c : ZMod N) * ((phi N T : SpecialLinearGroup (Fin 2) (ZMod N)) :
      Matrix (Fin 2) (Fin 2) (ZMod N)) i j = ((c * (T : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod N) := by
  simp [phi]

theorem decPos_iff (hG : GaussCycle) {α β k M u0 v0 D : ℤ} (hD : 0 < D)
    (hns : ∀ r : ℤ, r * r ≠ D) (hα : α ≠ 0) (hk : k ≠ 0) (hM : M ≠ 0) :
    decPos α β k M u0 v0 D = true ↔
      ∃ X Y : ℤ, X ^ 2 - D * Y ^ 2 = 4 * α * k ∧ Y ≡ v0 [ZMOD M] ∧
        X - β * Y ≡ 2 * α * u0 [ZMOD 2 * α * M] := by
  have hK : 4 * α * k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hα) hk
  unfold decPos
  generalize hNdef : (2 * |α| * |M|).toNat = N
  have hNz : (N : ℤ) = |2 * α * M| := by
    rw [← hNdef, Int.toNat_of_nonneg (by positivity), abs_mul, abs_mul]; norm_num
  have hNpos : 0 < N := by
    have : 0 < |2 * α * M| := abs_pos.2 (mul_ne_zero (mul_ne_zero two_ne_zero hα) hM)
    omega
  haveI : NeZero N := ⟨hNpos.ne'⟩
  obtain ⟨hω1, hω⟩ := ordSearch_spec (phi N (Umat D)) (N ^ 3)
    ⟨_, (lemmaB5 (phi N (Umat D))).1, (lemmaB5 (phi N (Umat D))).2.1,
      (lemmaB5 (phi N (Umat D))).2.2.1⟩
  -- the residues of an orbit point
  have hV : ∀ (i : ℕ) (e : Form × SL2) (S : SL2),
      phi N (Sstar D) * (phi N (Umat D) ^ i * phi N (e.2 * S⁻¹)) =
        phi N (orbMat D (i : ℤ) e.2 S) := by
    intro i e S
    simp only [orbMat, map_mul, zpow_natCast, map_pow, map_inv, mul_assoc]
  unfold decPosCore
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_gList, mem_nList,
    orbitHit_iff, hV, phi_entry]
  generalize ordSearch (phi N (Umat D)) (N ^ 3) = ω at hω1 hω ⊢
  constructor
  · rintro ⟨g, ⟨hg1, -, hgK⟩, n, ⟨hn0, hnm, hmn⟩, e, he, he1, i, -, ht | ht⟩
    · rw [testC_iff hNz] at ht
      refine ⟨_, _, ?_, ht⟩
      exact (lemmaB2 hG hD hns hK _ _).2 ⟨g, hg1, hgK, n, hn0, hnm, hmn, e, he, he1, i, _,
        Or.inl rfl, rfl, rfl⟩
    · rw [testC_iff hNz] at ht
      refine ⟨_, _, ?_, ht⟩
      refine (lemmaB2 hG hD hns hK _ _).2 ⟨g, hg1, hgK, n, hn0, hnm, hmn, e, he, he1, i, _,
        Or.inr rfl, ?_, ?_⟩ <;> simp
  · rintro ⟨X, Y, hXY, hc⟩
    obtain ⟨g, hg1, hgK, n, hn0, hnm, hmn, e, he, he1, k', T, hT, hX, hY⟩ :=
      (lemmaB2 hG hD hns hK X Y).1 hXY
    have hgle : g ≤ isq |4 * α * k| := by
      have h1 : g ^ 2 ≤ |4 * α * k| := Int.le_of_dvd (abs_pos.2 hK) ((dvd_abs _ _).2 hgK)
      have h2 := lt_isq_succ_sq (abs_nonneg (4 * α * k))
      have h3 := isq_nonneg |4 * α * k|
      nlinarith
    obtain ⟨j, hj, hpow⟩ : ∃ j < ω, phi N (Umat D) ^ k' = phi N (Umat D) ^ j := by
      refine ⟨(k' % (ω : ℤ)).toNat, ?_, ?_⟩
      · have := Int.emod_lt_of_pos k' (by exact_mod_cast hω1 : (0 : ℤ) < ω); omega
      · rw [zpow_eq_zpow_emod' k' hω, ← zpow_natCast,
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (by omega : ω ≠ 0)))]
    have hTj : phi N (orbMat D (j : ℤ) e.2 (rhoStar D (Qn D (4 * α * k / g ^ 2) n)).2) =
        phi N (orbMat D k' e.2 (rhoStar D (Qn D (4 * α * k / g ^ 2) n)).2) := by
      simp only [orbMat, map_mul, map_inv, map_zpow, zpow_natCast, map_pow, hpow]
    refine ⟨g, ⟨hg1, hgle, hgK⟩, n, ⟨hn0, hnm, hmn⟩, e, he, he1, j, hj, ?_⟩
    rw [← testC_iff hNz] at hc
    rcases hT with h | h
    · left
      rw [← phi_entry, ← phi_entry, hTj, phi_entry, phi_entry, ← h]
      rw [hX, hY] at hc
      exact hc
    · right
      rw [← phi_entry, ← phi_entry, hTj, phi_entry, phi_entry]
      have e0 : X = -g * (orbMat D k' e.2 (rhoStar D (Qn D (4 * α * k / g ^ 2) n)).2 :
          Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by rw [hX, h]; simp
      have e1 : Y = -g * (orbMat D k' e.2 (rhoStar D (Qn D (4 * α * k / g ^ 2) n)).2 :
          Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by rw [hY, h]; simp
      rw [e0, e1] at hc
      exact hc

/-- **Theorem B, correctness (`dec_correct`).** Under (G), for a form `αu² + βuv + γv²` whose
discriminant is not a square, `k ≠ 0` and `M ≠ 0`, `Dec` answers whether
`αu² + βuv + γv² = k` has a solution `(u, v) ≡ (u₀, v₀) (mod M)`. -/
theorem dec_correct (hG : GaussCycle) {α β γ k M u0 v0 : ℤ}
    (hΔ : ∀ r : ℤ, r * r ≠ β ^ 2 - 4 * α * γ) (hk : k ≠ 0) (hM : M ≠ 0) :
    Dec α β γ k M u0 v0 = true ↔
      ∃ u v : ℤ, α * u ^ 2 + β * u * v + γ * v ^ 2 = k ∧ u ≡ u0 [ZMOD M] ∧ v ≡ v0 [ZMOD M] := by
  have hα : α ≠ 0 := by rintro rfl; exact hΔ β (by ring)
  unfold Dec
  split_ifs with h
  · exact decNeg_iff hα h
  · have hD : 0 < β ^ 2 - 4 * α * γ :=
      lt_of_le_of_ne (not_lt.1 h) (fun e => hΔ 0 (by rw [← e]; ring))
    rw [decPos_iff hG hD hΔ hα hk hM, lemmaB1 hα]

/-- The decision of Theorem B as a `Decidable` instance (given (G)). -/
def decidableNonsplit (hG : GaussCycle) {α β γ k M u0 v0 : ℤ}
    (hΔ : ∀ r : ℤ, r * r ≠ β ^ 2 - 4 * α * γ) (hk : k ≠ 0) (hM : M ≠ 0) :
    Decidable (∃ u v : ℤ, α * u ^ 2 + β * u * v + γ * v ^ 2 = k ∧ u ≡ u0 [ZMOD M] ∧
      v ≡ v0 [ZMOD M]) :=
  decidable_of_iff _ (dec_correct hG hΔ hk hM)



/-! ### Lemma B4: the principal cycle closes within the fuel -/

/-- The right-neighbour map `R`. -/
def R (D : ℤ) (Q : Form) : Form := (nbr D Q).1

lemma R_det (D : ℤ) (Q : Form) : (R D Q).det = Q.det := det_nbr D Q

section B4

variable {D : ℤ} (hD : 0 < D) (hns : ∀ r : ℤ, r * r ≠ D)
include hD hns

/-- A reduced form of determinant `D` has `|a| ≤ ⌊√D⌋ + b`, `b ≤ ⌊√D⌋` and `⌊√D⌋ + 1 ≤ |c| + b`,
`|c| ≤ ⌊√D⌋ + b` (Lagarias (4.26)). -/
lemma reduced_bounds {Q : Form} (hQ : Q.det = D) (hr : Form.Reduced D Q) :
    |Q.a| ≤ isq D + Q.b ∧ Q.b ≤ isq D ∧ isq D + 1 ≤ |Q.c| + Q.b ∧ |Q.c| ≤ isq D + Q.b ∧
      0 < Q.b ∧ Q.a ≠ 0 ∧ Q.c ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have hs1 := isq_sq_lt hD.le hns
  have hs2 := lt_isq_succ_sq hD.le
  have hs0 := isq_nonneg D
  have hdet : |Q.a| * |Q.c| = D - Q.b ^ 2 := by
    have : Q.a * Q.c = Q.b ^ 2 - D := by simp only [Form.det] at hQ; linarith
    rw [← abs_mul, this, abs_of_neg (by linarith)]; ring
  have hbs : Q.b ≤ isq D := by nlinarith
  have ha : |Q.a| ≤ isq D + Q.b := by
    rcases h4 with h4 | h4
    · linarith
    · nlinarith
  have ha1 : isq D + 1 ≤ |Q.a| + Q.b := by
    by_contra h; push Not at h
    have : (|Q.a| + Q.b) ^ 2 ≤ isq D ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  have hca : 0 ≤ |Q.c| := abs_nonneg _
  have haa : 0 ≤ |Q.a| := abs_nonneg _
  refine ⟨ha, hbs, ?_, ?_, h1, ?_, ?_⟩
  · by_contra h; push Not at h
    have : |Q.a| * |Q.c| ≤ (isq D + Q.b) * (isq D - Q.b) := by
      apply mul_le_mul ha (by linarith) hca (by linarith)
    nlinarith
  · by_contra h; push Not at h
    have : (isq D + 1 - Q.b) * (isq D + 1 + Q.b) ≤ |Q.a| * |Q.c| := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) haa
    nlinarith
  · intro h; rw [h, abs_zero] at hdet; nlinarith
  · intro h; rw [h, abs_zero] at hdet; nlinarith

/-- **Lemma B4(i).** The right neighbour of a reduced form is reduced. -/
lemma R_reduced {Q : Form} (hQ : Q.det = D) (hr : Form.Reduced D Q) : Form.Reduced D (R D Q) := by
  rcases lt_trichotomy (Q.c ^ 2) D with h | h | h
  · exact reduced_of_win hD hns hQ h
  · exact absurd (by rw [← h, sq]) (hns Q.c)
  · obtain ⟨ha, hbs, hc1, hc2, hb, -, hc⟩ := reduced_bounds hD hns hQ hr
    have hs1 := isq_sq_lt hD.le hns
    have hs2 := lt_isq_succ_sq hD.le
    have hs0 := isq_nonneg D
    have hcs : isq D + 1 ≤ |Q.c| := by
      by_contra h'; push Not at h'
      have : Q.c ^ 2 ≤ isq D ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg Q.c]
      linarith
    -- the window representative is |c| − b
    have hw : winRep D Q.b Q.c = |Q.c| - Q.b := by
      unfold winRep
      have : (isq D + Q.b) % Q.c = isq D + Q.b - |Q.c| := by
        have hcm : (isq D + Q.b) % Q.c = (isq D + Q.b) % |Q.c| := by
          rcases abs_choice Q.c with e | e <;> simp [e, Int.emod_neg]
        have e1 : (isq D + Q.b) % |Q.c| = ((isq D + Q.b - |Q.c|) + |Q.c| * 1) % |Q.c| := by
          congr 1; ring
        rw [hcm, e1, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by linarith) (by linarith)
      rw [this]; ring
    obtain ⟨ea, eb, -⟩ := stepWith_spec Q hc (dvd_winRep D Q.b Q.c)
    unfold R nbr Form.Reduced
    rw [ea, eb, hw]
    refine ⟨by linarith, by nlinarith, by nlinarith, Or.inr (by nlinarith)⟩

/-- `R` is injective on reduced forms of determinant `D`. -/
lemma R_inj {Q Q' : Form} (hQ : Q.det = D) (hQ' : Q'.det = D) (hr : Form.Reduced D Q)
    (hr' : Form.Reduced D Q') (h : R D Q = R D Q') : Q = Q' := by
  obtain ⟨-, hbs, hc1, -, hb, -, hc⟩ := reduced_bounds hD hns hQ hr
  obtain ⟨-, hbs', hc1', -, hb', -, hc'⟩ := reduced_bounds hD hns hQ' hr'
  obtain ⟨ea, eb, -⟩ := stepWith_spec Q hc (dvd_winRep D Q.b Q.c)
  obtain ⟨ea', eb', -⟩ := stepWith_spec Q' hc' (dvd_winRep D Q'.b Q'.c)
  have hcc : Q.c = Q'.c := by
    have := congrArg Form.a h; unfold R nbr at this; rw [ea, ea'] at this; exact this
  have hww : winRep D Q.b Q.c = winRep D Q'.b Q'.c := by
    have := congrArg Form.b h; unfold R nbr at this; rw [eb, eb'] at this; exact this
  -- `b ≡ b' (mod c)` and both lie in the window `[⌊√D⌋ − |c| + 1, ⌊√D⌋]`
  have hd : Q.c ∣ Q.b - Q'.b := by
    have h1 := dvd_winRep D Q.b Q.c
    have h2 := dvd_winRep D Q'.b Q'.c
    rw [← hww, ← hcc] at h2
    have := dvd_sub h1 h2
    rwa [show Q.b + winRep D Q.b Q.c - (Q'.b + winRep D Q.b Q.c) = Q.b - Q'.b by ring] at this
  have hbb : Q.b = Q'.b := by
    rw [← hcc] at hc1'
    have hlt : |Q.b - Q'.b| < |Q.c| := by rw [abs_lt]; constructor <;> linarith
    have := Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).2 hd) hlt
    linarith
  have haa : Q.a = Q'.a := by
    have e1 : Q.a * Q.c = Q.b ^ 2 - D := by simp only [Form.det] at hQ; linarith
    have e2 : Q'.a * Q'.c = Q'.b ^ 2 - D := by simp only [Form.det] at hQ'; linarith
    rw [← hcc, ← hbb] at e2
    exact mul_right_cancel₀ hc (e1.trans e2.symm)
  ext <;> assumption

lemma R_iter_reduced (n : ℕ) : Form.Reduced D ((R D)^[n] (tI D)) ∧ ((R D)^[n] (tI D)).det = D := by
  induction n with
  | zero => exact ⟨tI_reduced hD hns, by simp [tI, Form.det]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨R_reduced hD hns ih.2 ih.1, by rw [R_det, ih.2]⟩

/-- `Ĩ` is periodic under `R`, with period at most `⌊√D⌋(4⌊√D⌋ + 3)`. -/
lemma tI_periodic : ∃ d, 1 ≤ d ∧ d ≤ (isq D).toNat * (4 * (isq D).toNat + 3) ∧
    (R D)^[d] (tI D) = tI D := by
  classical
  set s := isq D
  set box : Finset (ℤ × ℤ) := Finset.Icc (-(2 * s + 1)) (2 * s + 1) ×ˢ Finset.Icc 1 s
  have hcard : box.card = (4 * s.toNat + 3) * s.toNat := by
    have hs0 := isq_nonneg D
    simp only [box, Finset.card_product, Int.card_Icc]
    have e1 : (2 * s + 1 + 1 - -(2 * s + 1)).toNat = 4 * s.toNat + 3 := by omega
    have e2 : (s + 1 - 1).toNat = s.toNat := by omega
    rw [e1, e2]
  let f : ℕ → ℤ × ℤ := fun i => (((R D)^[i] (tI D)).a, ((R D)^[i] (tI D)).b)
  have hmaps : ∀ i ∈ Finset.range (box.card + 1), f i ∈ box := by
    intro i _
    obtain ⟨ha, hbs, -, -, hb, -, -⟩ :=
      reduced_bounds hD hns (R_iter_reduced hD hns i).2 (R_iter_reduced hD hns i).1
    simp only [f, box, Finset.mem_product, Finset.mem_Icc]
    rw [abs_le] at ha
    refine ⟨⟨by linarith, by linarith⟩, by linarith, hbs⟩
  obtain ⟨i, hi, j, hj, hij, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  -- equal `(a, b)` and equal determinant give equal forms
  have heq : ∀ x y : ℕ, f x = f y → (R D)^[x] (tI D) = (R D)^[y] (tI D) := by
    intro x y hxy
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨hrx, hdx⟩ := R_iter_reduced hD hns x
    obtain ⟨hry, hdy⟩ := R_iter_reduced hD hns y
    obtain ⟨-, -, -, -, -, hax, -⟩ := reduced_bounds hD hns hdx hrx
    have e1 : ((R D)^[x] (tI D)).a * ((R D)^[x] (tI D)).c = ((R D)^[x] (tI D)).b ^ 2 - D := by
      simp only [Form.det] at hdx; linarith
    have e2 : ((R D)^[y] (tI D)).a * ((R D)^[y] (tI D)).c = ((R D)^[y] (tI D)).b ^ 2 - D := by
      simp only [Form.det] at hdy; linarith
    rw [← hxy.1, ← hxy.2] at e2
    ext
    · exact hxy.1
    · exact hxy.2
    · exact mul_left_cancel₀ hax (e1.trans e2.symm)
  -- cancel `R^min`
  have cancel : ∀ m d : ℕ, (R D)^[m] (tI D) = (R D)^[m] ((R D)^[d] (tI D)) → tI D = (R D)^[d] (tI D) := by
    intro m d
    induction m with
    | zero => simp
    | succ m ih =>
      intro h
      apply ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have hr1 := R_iter_reduced hD hns m
      have hr2 := R_iter_reduced hD hns (m + d)
      rw [← Function.iterate_add_apply] at h ⊢
      exact R_inj hD hns hr1.2 hr2.2 hr1.1 hr2.1 h
  simp only [Finset.mem_range] at hi hj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i, by omega, ?_, ?_⟩
    · rw [hcard] at hj
      generalize hP : (4 * s.toNat + 3) * s.toNat = P at hj
      rw [Nat.mul_comm, hP]; omega
    · have := heq i j hf
      rw [show j = i + (j - i) by omega, Function.iterate_add_apply] at this
      exact (cancel i (j - i) this).symm
  · refine ⟨i - j, by omega, ?_, ?_⟩
    · rw [hcard] at hi
      generalize hP : (4 * s.toNat + 3) * s.toNat = P at hi
      rw [Nat.mul_comm, hP]; omega
    · have := heq j i hf.symm
      rw [show i = j + (i - j) by omega, Function.iterate_add_apply] at this
      exact (cancel j (i - j) this).symm

lemma cycleAux_closes : ∀ (f : ℕ) (Q : Form) (L : SL2),
    (∃ d, 1 ≤ d ∧ d ≤ f ∧ (R D)^[d] Q = tI D) → ∃ e ∈ cycleAux D f Q L, e.1 = tI D
  | 0, _, _, ⟨d, h1, h2, _⟩ => by omega
  | f + 1, Q, L, ⟨d, h1, h2, hd⟩ => by
    simp only [cycleAux]
    split_ifs with h
    · exact ⟨_, List.mem_singleton_self _, h⟩
    · have hd2 : 2 ≤ d := by
        by_contra h'
        have : d = 1 := by omega
        subst this; exact h hd
      obtain ⟨e, he, he1⟩ := cycleAux_closes f (nbr D Q).1 (L * (nbr D Q).2)
        ⟨d - 1, by omega, by omega, by
          rw [← hd, show d = (d - 1) + 1 by omega, Function.iterate_succ_apply]; rfl⟩
      exact ⟨e, List.mem_cons_of_mem _ he, he1⟩

/-- **Lemma B4(ii), closure.** The computed principal cycle contains `Ĩ` (necessarily as its last
entry, `cycleAux_last`): the loop of step 2a returns to `Ĩ` within the fuel `8D + 8`. -/
theorem cycle_closes : ∃ e ∈ cycle D, e.1 = tI D := by
  obtain ⟨d, h1, h2, hd⟩ := tI_periodic hD hns
  have hs0 := isq_nonneg D
  have hsD : isq D ≤ D := by
    have := isq_sq_le hD.le; nlinarith
  have hfuel : d ≤ fuel D := by
    unfold fuel
    have : (isq D).toNat * (4 * (isq D).toNat + 3) ≤ 8 * D.toNat + 8 := by
      have e : ((isq D).toNat : ℤ) = isq D := Int.toNat_of_nonneg hs0
      have e' : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg hD.le
      have hs2 := isq_sq_le hD.le
      zify; rw [e, e']; nlinarith
    omega
  exact cycleAux_closes hD hns _ _ _ ⟨d, h1, hfuel, hd⟩

end B4

/-- Only the last entry of the computed cycle can be `Ĩ`; with `cycle_closes`, the list is exactly
`Q^{(1)}, …, Q^{(2p)}` with `2p` the first return to `Ĩ`, as in Lagarias §5.1. -/
lemma cycleAux_ne_tI (D : ℤ) : ∀ (f : ℕ) (Q : Form) (L : SL2) (l₁ l₂ : List (Form × SL2))
    (e : Form × SL2), cycleAux D f Q L = l₁ ++ e :: l₂ → l₂ ≠ [] → e.1 ≠ tI D
  | 0, _, _, l₁, l₂, e, h, _ => by simp [cycleAux] at h
  | f + 1, Q, L, l₁, l₂, e, h, hl => by
    simp only [cycleAux] at h
    split_ifs at h with hq
    · rcases l₁ with _ | ⟨x, l₁⟩
      · simp at h; exact absurd h.2 hl
      · simp at h
    · rcases l₁ with _ | ⟨x, l₁⟩
      · simp only [List.nil_append, List.cons.injEq] at h
        rw [← h.1]; exact hq
      · simp only [List.cons_append, List.cons.injEq] at h
        exact cycleAux_ne_tI D f _ _ l₁ l₂ e h.2 hl

end Smale5.Gauss
