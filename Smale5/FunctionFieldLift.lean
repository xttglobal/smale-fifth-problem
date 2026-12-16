/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Defs
import Smale5.FunctionFieldGenus
import Smale5.FunctionFieldPoles
import Smale5.AbsIrredDescent
import P.M90260
import P.M09545
import P.M03906
import P.M54283
import P.M14575
import Mathlib

/-!
# (B3) `LiftNonsingular`, proved from the function-field library of project-06

This file uses the uniqueness of the function field of `G`, the base change `ℚ(T) → ℚ̄(T)` and the
valuations of polynomials in a transcendental (`FunctionFieldPoles.lean`) and the function field
`Frac(ℚ̄[X₀,X₁]/(G))` (`FunctionFieldGenus.lean`). It proves the uniqueness of the place centred at a
non-singular point (`placeUnique`) and the assembly `liftNonsingular`.

Assembly. `(ℚ̄(T), P, Q)` is function-field data of `G = f` over `ℚ̄`, isomorphic to `Frac(ℚ̄[X₀,X₁]/(G))`,
so `H(P, Q) = 0 ⇒ G ∣ H`. Hence the ideal `(P - a, Q - b)` of `ℚ̄[P, Q]` is proper (`G(a, b) = 0`), and
`w990304` gives a place `v` of `ℚ̄(T)` centred at `(a, b)`. Either `v(T) > 1` (the point `T = ∞`) or some
root `t₀` of `A - aB` has `v(T - t₀) < 1`; in both cases `P, Q` are regular at the point and take the
values `(a, b)` there. Each such point carries a place centred at `(a, b)` and distinct points carry
distinct places, so by `placeUnique` the point is unique; `Gal(ℚ̄/ℚ)` permutes these points, so it is
rational, `t₀ = u/v` in lowest terms (or `(1 : 0)`), and the binary forms give the conclusion.
-/

noncomputable section

open Polynomial IntermediateField
open EffectiveMordellSharp.Arithmetic.PlaneModel EffectiveMordellSharp.Arithmetic.IntegralPoints

namespace Smale5B

open Smale5

section PU
open MvPolynomial

/-- Uniqueness of the place centred at a non-singular point. -/
def PlaceUnique : Prop :=
  ∀ (G : MvPolynomial (Fin 2) Qbar) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (x y : Ω),
    Transcendental Qbar x → Qbar⟮x, y⟯ = ⊤ → MvPolynomial.aeval ![x, y] G = 0 →
    ∀ a b : Qbar, MvPolynomial.eval ![a, b] G = 0 →
      (MvPolynomial.eval ![a, b] (pderiv 0 G) ≠ 0 ∨ MvPolynomial.eval ![a, b] (pderiv 1 G) ≠ 0) →
      ∀ v w : Place Ω, v.1 (x - algebraMap Qbar Ω a) < 1 → v.1 (y - algebraMap Qbar Ω b) < 1 →
        w.1 (x - algebraMap Qbar Ω a) < 1 → w.1 (y - algebraMap Qbar Ω b) < 1 → v = w

/-- Taylor at `(a, b)` to first order. -/
theorem taylor1 (a b : Qbar) (W : MvPolynomial (Fin 2) Qbar) :
    ∃ W₁ W₂, W = MvPolynomial.C (MvPolynomial.eval ![a, b] W) + (MvPolynomial.X 0 - MvPolynomial.C a) * W₁ + (MvPolynomial.X 1 - MvPolynomial.C b) * W₂ := by
  induction W using MvPolynomial.induction_on with
  | C c => exact ⟨0, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨p₁, p₂, hp⟩ := hp
    obtain ⟨q₁, q₂, hq⟩ := hq
    refine ⟨p₁ + q₁, p₂ + q₂, ?_⟩
    rw [map_add, map_add]
    linear_combination hp + hq
  | mul_X p i hp =>
    obtain ⟨p₁, p₂, hp⟩ := hp
    fin_cases i
    · refine ⟨p + MvPolynomial.C a * p₁, MvPolynomial.C a * p₂, ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, Fin.zero_eta, Matrix.cons_val_zero, MvPolynomial.C_mul]
      linear_combination MvPolynomial.C a * hp
    · refine ⟨MvPolynomial.C b * p₁, p + MvPolynomial.C b * p₂, ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, MvPolynomial.C_mul]
      linear_combination MvPolynomial.C b * hp

section
variable {Ω : Type} [Field Ω] [Algebra Qbar Ω]

theorem v_const' (v : Place Ω) (c : Qbar) : v.1 (algebraMap Qbar Ω c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (v.2.2 c hc).le

theorem v_aeval_le' (v : Place Ω) {x y : Ω} (hx : v.1 x ≤ 1) (hy : v.1 y ≤ 1) (W : MvPolynomial (Fin 2) Qbar) :
    v.1 (MvPolynomial.aeval ![x, y] W) ≤ 1 := by
  induction W using MvPolynomial.induction_on with
  | C c => simpa using v_const' v c
  | add p q hp hq => rw [map_add]; exact (v.1.map_add _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    refine mul_le_one' hp ?_
    fin_cases i
    · simpa using hx
    · simpa using hy

/-- A place centred at `(a, b)`. -/
def Centred (v : Place Ω) (x y : Ω) (a b : Qbar) : Prop :=
  v.1 (x - algebraMap Qbar Ω a) < 1 ∧ v.1 (y - algebraMap Qbar Ω b) < 1

theorem Centred.le_one {v : Place Ω} {x y : Ω} {a b : Qbar} (h : Centred v x y a b) :
    v.1 x ≤ 1 ∧ v.1 y ≤ 1 := by
  constructor
  · have : x = (x - algebraMap Qbar Ω a) + algebraMap Qbar Ω a := by ring
    rw [this]; exact (v.1.map_add _ _).trans (max_le h.1.le (v_const' v a))
  · have : y = (y - algebraMap Qbar Ω b) + algebraMap Qbar Ω b := by ring
    rw [this]; exact (v.1.map_add _ _).trans (max_le h.2.le (v_const' v b))

/-- `aeval (W₁ ...)` decomposition evaluated. -/
theorem aeval_taylor1 (x y : Ω) (a b : Qbar) (W W₁ W₂ : MvPolynomial (Fin 2) Qbar)
    (h : W = MvPolynomial.C (MvPolynomial.eval ![a, b] W) + (MvPolynomial.X 0 - MvPolynomial.C a) * W₁ + (MvPolynomial.X 1 - MvPolynomial.C b) * W₂) :
    MvPolynomial.aeval ![x, y] W = algebraMap Qbar Ω (MvPolynomial.eval ![a, b] W) + (x - algebraMap Qbar Ω a) * MvPolynomial.aeval ![x, y] W₁ +
      (y - algebraMap Qbar Ω b) * MvPolynomial.aeval ![x, y] W₂ := by
  conv_lhs => rw [h]
  simp

theorem v_good {v : Place Ω} {x y : Ω} {a b : Qbar} (hc : Centred v x y a b) (W : MvPolynomial (Fin 2) Qbar)
    (hW : MvPolynomial.eval ![a, b] W ≠ 0) : v.1 (MvPolynomial.aeval ![x, y] W) = 1 := by
  obtain ⟨W₁, W₂, h⟩ := taylor1 a b W
  rw [aeval_taylor1 x y a b W W₁ W₂ h, add_assoc, v.1.map_add_eq_of_lt_left, v.2.2 _ hW]
  rw [v.2.2 _ hW]
  refine lt_of_le_of_lt (v.1.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (v_aeval_le' v hc.le_one.1 hc.le_one.2 _)) hc.1
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (v_aeval_le' v hc.le_one.1 hc.le_one.2 _)) hc.2

theorem pderiv_taylor (a b : Qbar) (W W₁ W₂ : MvPolynomial (Fin 2) Qbar)
    (h : W = MvPolynomial.C (MvPolynomial.eval ![a, b] W) + (MvPolynomial.X 0 - MvPolynomial.C a) * W₁ + (MvPolynomial.X 1 - MvPolynomial.C b) * W₂) :
    MvPolynomial.eval ![a, b] (pderiv 0 W) = MvPolynomial.eval ![a, b] W₁ ∧ MvPolynomial.eval ![a, b] (pderiv 1 W) = MvPolynomial.eval ![a, b] W₂ := by
  constructor
  · conv_lhs => rw [h]
    simp [Derivation.leibniz, pderiv_X]
  · conv_lhs => rw [h]
    simp [Derivation.leibniz, pderiv_X]

/-- `Good z`: `z = W(x, y)` with `W(a, b) ≠ 0`. -/
def Good (x y : Ω) (a b : Qbar) (z : Ω) : Prop := ∃ W : MvPolynomial (Fin 2) Qbar, z = MvPolynomial.aeval ![x, y] W ∧ MvPolynomial.eval ![a, b] W ≠ 0

theorem Good.mul {x y : Ω} {a b : Qbar} {z z' : Ω} (h : Good x y a b z) (h' : Good x y a b z') :
    Good x y a b (z * z') := by
  obtain ⟨W, rfl, hW⟩ := h
  obtain ⟨W', rfl, hW'⟩ := h'
  exact ⟨W * W', by rw [map_mul], by rw [map_mul]; exact mul_ne_zero hW hW'⟩

theorem Good.v_eq {v : Place Ω} {x y : Ω} {a b : Qbar} (hc : Centred v x y a b) {z : Ω} (h : Good x y a b z) :
    v.1 z = 1 := by
  obtain ⟨W, rfl, hW⟩ := h
  exact v_good hc W hW

/-- Step 2: descent. -/
theorem descent {x y : Ω} {a b : Qbar} {π D : Ω} (hD : Good x y a b D) (hπ0 : π ≠ 0)
    {α β : Ω} (hα : ∃ Wα : MvPolynomial (Fin 2) Qbar, α = MvPolynomial.aeval ![x, y] Wα)
    (hβ : ∃ Wβ : MvPolynomial (Fin 2) Qbar, β = MvPolynomial.aeval ![x, y] Wβ)
    (hs : (x - algebraMap Qbar Ω a) * D = π * α) (hr : (y - algebraMap Qbar Ω b) * D = π * β)
    {v₀ : Place Ω} (hv₀ : Centred v₀ x y a b) (hπv : v₀.1 π < 1) :
    ∀ (n : ℕ) (W : MvPolynomial (Fin 2) Qbar), MvPolynomial.aeval ![x, y] W ≠ 0 →
      v₀.1 (MvPolynomial.aeval ![x, y] W) = WithZero.exp (-(n : ℤ)) →
      ∃ (k : ℕ) (D' N' : Ω), Good x y a b D' ∧ Good x y a b N' ∧ MvPolynomial.aeval ![x, y] W * D' = π ^ k * N' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hW0 hWn
  by_cases hWp : MvPolynomial.eval ![a, b] W ≠ 0
  · exact ⟨0, 1, MvPolynomial.aeval ![x, y] W, ⟨1, by simp, by simp⟩, ⟨W, rfl, hWp⟩, by simp⟩
  push Not at hWp
  obtain ⟨W₁, W₂, h⟩ := taylor1 a b W
  obtain ⟨Wα, rfl⟩ := hα
  obtain ⟨Wβ, rfl⟩ := hβ
  obtain ⟨WD, rfl, hWD⟩ := hD
  have hz := aeval_taylor1 x y a b W W₁ W₂ h
  rw [hWp, map_zero, zero_add] at hz
  -- `z D = π z'`
  set W' := Wα * W₁ + Wβ * W₂ with hW'
  have hzD : MvPolynomial.aeval ![x, y] W * MvPolynomial.aeval ![x, y] WD = π * MvPolynomial.aeval ![x, y] W' := by
    rw [hz, hW', map_add, map_mul, map_mul]
    linear_combination (MvPolynomial.aeval ![x, y] W₁) * hs + (MvPolynomial.aeval ![x, y] W₂) * hr
  have hD0 : MvPolynomial.aeval ![x, y] WD ≠ 0 := fun h0 => by
    have := v_good hv₀ WD hWD; rw [h0, map_zero] at this; exact zero_ne_one this
  have hz'0 : MvPolynomial.aeval ![x, y] W' ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hzD; exact mul_ne_zero hW0 hD0 hzD
  -- the value goes up
  have hvD := v_good hv₀ WD hWD
  have hπ0' : v₀.1 π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
  have hval : v₀.1 (MvPolynomial.aeval ![x, y] W') * v₀.1 π = v₀.1 (MvPolynomial.aeval ![x, y] W) := by
    have := congrArg v₀.1 hzD
    rw [map_mul, map_mul, hvD, mul_one] at this
    rw [this, mul_comm]
  have hz'ne : v₀.1 (MvPolynomial.aeval ![x, y] W') ≠ 0 := (Valuation.ne_zero_iff _).2 hz'0
  have hle : v₀.1 (MvPolynomial.aeval ![x, y] W') ≤ 1 := v_aeval_le' v₀ hv₀.le_one.1 hv₀.le_one.2 _
  set m := WithZero.log (v₀.1 (MvPolynomial.aeval ![x, y] W')) with hm
  have hm0 : m ≤ 0 := by
    have := (WithZero.log_le_log hz'ne one_ne_zero).2 hle; simpa using this
  have hlogπ : WithZero.log (v₀.1 π) < 0 := by
    have := (WithZero.log_lt_log hπ0' one_ne_zero).2 hπv; simpa using this
  have hsum : m + WithZero.log (v₀.1 π) = -(n : ℤ) := by
    rw [hm, ← WithZero.log_mul hz'ne hπ0', hval, hWn, WithZero.log_exp]
  have hlt : (-m).toNat < n := by omega
  obtain ⟨k, D', N', hD', hN', e⟩ := ih (-m).toNat hlt W' hz'0 (by
    rw [← WithZero.exp_log hz'ne, ← hm]; congr 1; omega)
  refine ⟨k + 1, MvPolynomial.aeval ![x, y] WD * D', N', Good.mul ⟨WD, rfl, hWD⟩ hD', hN', ?_⟩
  rw [← mul_assoc, hzD, mul_assoc, e]; ring

end

/-- **Uniqueness of the place centred at a non-singular point.** -/
theorem placeUnique : PlaceUnique := by
  intro G Ω _ _ x y hx hgen hG a b hGp hns v w hv1 hv2 hw1 hw2
  have hcv : Centred v x y a b := ⟨hv1, hv2⟩
  have hcw : Centred w x y a b := ⟨hw1, hw2⟩
  obtain ⟨G₁, G₂, hGt⟩ := taylor1 a b G
  obtain ⟨hd0, hd1⟩ := pderiv_taylor a b G G₁ G₂ hGt
  have hrel := aeval_taylor1 x y a b G G₁ G₂ hGt
  rw [hG, hGp, map_zero, zero_add] at hrel
  set s := x - algebraMap Qbar Ω a
  set r := y - algebraMap Qbar Ω b
  set g₁ := MvPolynomial.aeval ![x, y] G₁
  set g₂ := MvPolynomial.aeval ![x, y] G₂
  have hs0 : s ≠ 0 := fun h => hx (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap a)
  -- step 1: a uniformizer
  obtain ⟨π, D, α, β, hD, hα, hβ, hsD, hrD, hπ0, hπcentred⟩ :
      ∃ π D α β : Ω, Good x y a b D ∧ (∃ Wα : MvPolynomial (Fin 2) Qbar, α = MvPolynomial.aeval ![x, y] Wα) ∧
        (∃ Wβ : MvPolynomial (Fin 2) Qbar, β = MvPolynomial.aeval ![x, y] Wβ) ∧
        s * D = π * α ∧ r * D = π * β ∧ π ≠ 0 ∧ ∀ u : Place Ω, Centred u x y a b → u.1 π < 1 := by
    rcases hns with h0 | h1
    · -- `∂₀G(a,b) ≠ 0`: `π = r`
      have hg₁ : Good x y a b g₁ := ⟨G₁, rfl, hd0 ▸ h0⟩
      have hr0 : r ≠ 0 := by
        intro hr
        rw [hr, zero_mul, add_zero] at hrel
        have := hg₁.v_eq hcv
        rw [(mul_eq_zero.1 hrel.symm).resolve_left hs0, map_zero] at this
        exact zero_ne_one this
      refine ⟨r, g₁, -g₂, g₁, hg₁, ⟨-G₂, by rw [map_neg]⟩, ⟨G₁, rfl⟩, ?_, by ring, hr0, fun u hu => hu.2⟩
      linear_combination (-1 : Ω) * hrel
    · have hg₂ : Good x y a b g₂ := ⟨G₂, rfl, hd1 ▸ h1⟩
      refine ⟨s, g₂, g₂, -g₁, hg₂, ⟨G₂, rfl⟩, ⟨-G₁, by rw [map_neg]⟩, by ring, ?_, hs0, fun u hu => hu.1⟩
      linear_combination (-1 : Ω) * hrel
  -- step 2: every nonzero `W(x,y)` is `π^k` times a unit at every centred place
  have hdec : ∀ W : MvPolynomial (Fin 2) Qbar, MvPolynomial.aeval ![x, y] W ≠ 0 →
      ∃ k : ℕ, ∀ u : Place Ω, Centred u x y a b → u.1 (MvPolynomial.aeval ![x, y] W) = u.1 π ^ k := by
    intro W hW0
    have hne : v.1 (MvPolynomial.aeval ![x, y] W) ≠ 0 := (Valuation.ne_zero_iff _).2 hW0
    have hle : v.1 (MvPolynomial.aeval ![x, y] W) ≤ 1 := v_aeval_le' v hcv.le_one.1 hcv.le_one.2 _
    have hlog : WithZero.log (v.1 (MvPolynomial.aeval ![x, y] W)) ≤ 0 := by
      have := (WithZero.log_le_log hne one_ne_zero).2 hle; simpa using this
    obtain ⟨k, D', N', hD', hN', e⟩ := descent hD hπ0 hα hβ hsD hrD hcv (hπcentred v hcv)
      (-(WithZero.log (v.1 (MvPolynomial.aeval ![x, y] W)))).toNat W hW0 (by
        conv_lhs => rw [← WithZero.exp_log hne]
        congr 1; omega)
    refine ⟨k, fun u hu => ?_⟩
    have := congrArg u.1 e
    rw [map_mul, map_mul, hD'.v_eq hu, hN'.v_eq hu, mul_one, mul_one, map_pow] at this
    exact this
  -- every element is a quotient
  have hquot : ∀ z : Ω, ∃ W₁ W₂ : MvPolynomial (Fin 2) Qbar, z = MvPolynomial.aeval ![x, y] W₁ / MvPolynomial.aeval ![x, y] W₂ := by
    intro z
    have hz : z ∈ Qbar⟮x, y⟯ := hgen ▸ IntermediateField.mem_top
    rw [← Matrix.range_cons_cons_empty x y ![]] at hz
    exact (mem_adjoin_range_iff Qbar ![x, y] z).1 hz
  -- step 3: `u(π) = exp(-1)` at every centred place
  have hπval : ∀ u : Place Ω, Centred u x y a b → u.1 π = WithZero.exp (-1) := by
    intro u hu
    have hπu : u.1 π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
    obtain ⟨z, hz⟩ := u.2.1 (WithZero.exp (-1))
    obtain ⟨W₁, W₂, rfl⟩ := hquot z
    have h2 : MvPolynomial.aeval ![x, y] W₂ ≠ 0 := by
      intro h; rw [h, div_zero, map_zero] at hz; exact WithZero.exp_ne_zero hz.symm
    have h1 : MvPolynomial.aeval ![x, y] W₁ ≠ 0 := by
      intro h; rw [h, zero_div, map_zero] at hz; exact WithZero.exp_ne_zero hz.symm
    obtain ⟨k₁, hk₁⟩ := hdec W₁ h1
    obtain ⟨k₂, hk₂⟩ := hdec W₂ h2
    rw [map_div₀, hk₁ u hu, hk₂ u hu] at hz
    have hlog := congrArg WithZero.log hz
    rw [WithZero.log_div (pow_ne_zero _ hπu) (pow_ne_zero _ hπu), WithZero.log_pow, WithZero.log_pow,
      WithZero.log_exp] at hlog
    have hneg : WithZero.log (u.1 π) < 0 := by
      have := (WithZero.log_lt_log hπu one_ne_zero).2 (hπcentred u hu); simpa using this
    have hmul : WithZero.log (u.1 π) * ((k₁ : ℤ) - k₂) = -1 := by
      rw [← hlog]; simp only [nsmul_eq_mul]; ring
    have : WithZero.log (u.1 π) = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one hmul with h | h <;> omega
    rw [← WithZero.exp_log hπu, this]
  -- conclusion
  have hval : ∀ z : Ω, v.1 z = w.1 z := by
    intro z
    obtain ⟨W₁, W₂, rfl⟩ := hquot z
    rw [map_div₀, map_div₀]
    have key : ∀ W : MvPolynomial (Fin 2) Qbar, v.1 (MvPolynomial.aeval ![x, y] W) = w.1 (MvPolynomial.aeval ![x, y] W) := by
      intro W
      by_cases h : MvPolynomial.aeval ![x, y] W = 0
      · rw [h, map_zero, map_zero]
      obtain ⟨k, hk⟩ := hdec W h
      rw [hk v hcv, hk w hcw, hπval v hcv, hπval w hcw]
    rw [key, key]
  exact Subtype.ext (Valuation.ext hval)

end PU


/-! ### 6. (B3) assembly -/

section hevsec
variable {R : Type*} [CommRing R]

@[simp] lemma hev_add (p q : R[X]) (m : ℕ) (u v : R) :
    hev (p + q) m u v = hev p m u v + hev q m u v := by
  simp [hev]

lemma hev_monomial (n m : ℕ) (r : R) (u v : R) :
    hev (monomial n r) m u v = if n ≤ m then r * u ^ n * v ^ (m - n) else 0 := by
  split_ifs with h
  · simp only [hev, homogenize_monomial h, MvPolynomial.eval_monomial]
    simp [Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]
  · simp [hev, homogenize_monomial_of_lt (not_le.mp h)]

lemma hev_map {S : Type*} [CommRing S] (φ : R →+* S) (p : R[X]) (m : ℕ) (u v : R) :
    hev (p.map φ) m (φ u) (φ v) = φ (hev p m u v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, hp, hq]
  | monomial n r =>
    rw [Polynomial.map_monomial, hev_monomial, hev_monomial]
    split_ifs <;> simp

lemma hev_one_zero (p : R[X]) (m : ℕ) : hev p m 1 0 = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [hev_add, hp, hq, coeff_add]
  | monomial n r =>
    rw [hev_monomial, coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · rw [zero_pow (by omega), mul_zero]
    · omega
    · rfl

end hevsec

lemma hev_eval {K : Type*} [Field K] (p : K[X]) {m : ℕ} (hp : p.natDegree ≤ m) (u v : K) (hv : v ≠ 0) :
    hev p m u v = p.eval (u / v) * v ^ m := by
  rw [hev, eval_homogenize hp _ (by simpa using hv)]
  simp

section Pts
variable {Ω : Type} [Field Ω] [Algebra Qbar Ω]

/-- Value of `p(t)/q(t)` at a place over `t = β` where `q(β) ≠ 0`. -/
theorem val_at {v : Place Ω} {t : Ω} {β : Qbar} (hv : v.1 (t - algebraMap Qbar Ω β) < 1)
    {p q : Qbar[X]} (hq : q.eval β ≠ 0) :
    v.1 (aeval t p / aeval t q - algebraMap Qbar Ω (p.eval β / q.eval β)) < 1 := by
  have hq1 : v.1 (aeval t q) = 1 := by
    rw [← aeval_taylor t β q]; exact v_aeval_eq_one v hv _ (by rwa [taylor_coeff_zero])
  have hq0 : aeval t q ≠ 0 := fun h => by rw [h, map_zero] at hq1; exact zero_ne_one hq1
  set N := p * C (q.eval β) - q * C (p.eval β)
  have hN : N.eval β = 0 := by simp [N]; ring
  have he : aeval t p / aeval t q - algebraMap Qbar Ω (p.eval β / q.eval β) =
      aeval t N / (aeval t q * algebraMap Qbar Ω (q.eval β)) := by
    have : algebraMap Qbar Ω (q.eval β) ≠ 0 := (_root_.map_ne_zero _).2 hq
    simp only [N, map_sub, map_mul, aeval_C, map_div₀]
    field_simp
  rw [he, map_div₀, map_mul, hq1, v.2.2 _ hq, mul_one, div_one, ← aeval_taylor t β N]
  exact v_aeval_lt_one v hv _ (by rwa [taylor_coeff_zero])

/-- At a place over `t = β` centred where `p(t)/q(t) ≡ c`, with `p, q` coprime: `q(β) ≠ 0`, `p(β) = c q(β)`. -/
theorem point_of_centred {v : Place Ω} {t : Ω} (ht : Transcendental Qbar t) {β : Qbar}
    (hv : v.1 (t - algebraMap Qbar Ω β) < 1) {p q : Qbar[X]} (hco : IsCoprime p q) (hq : q ≠ 0) {c : Qbar}
    (hc : v.1 (aeval t p / aeval t q - algebraMap Qbar Ω c) < 1) : q.eval β ≠ 0 ∧ p.eval β = c * q.eval β := by
  have hle : v.1 (aeval t p / aeval t q) ≤ 1 := by
    have : aeval t p / aeval t q = (aeval t p / aeval t q - algebraMap Qbar Ω c) + algebraMap Qbar Ω c := by ring
    rw [this]; exact (v.1.map_add _ _).trans (max_le hc.le (v_const v c))
  have hqβ : q.eval β ≠ 0 := fun h0 =>
    absurd hle (not_le.2 (pole_finite ht hv hq h0 (fun ha => not_both_root hco β ha h0)))
  refine ⟨hqβ, ?_⟩
  have h2 := val_at (p := p) hv hqβ
  have h3 : v.1 (algebraMap Qbar Ω (p.eval β / q.eval β - c)) < 1 := by
    have : algebraMap Qbar Ω (p.eval β / q.eval β - c) =
        (aeval t p / aeval t q - algebraMap Qbar Ω c) - (aeval t p / aeval t q - algebraMap Qbar Ω (p.eval β / q.eval β)) := by
      rw [map_sub]; ring
    rw [this]; exact lt_of_le_of_lt (v.1.map_sub _ _) (max_lt hc h2)
  by_contra hne
  have : p.eval β / q.eval β - c ≠ 0 := by
    intro h; apply hne; field_simp at h; linear_combination h
  rw [v.2.2 _ this] at h3; exact lt_irrefl 1 h3

/-- `p(t)/q(t)` in terms of `u = t⁻¹`. -/
theorem div_reflect {t : Ω} (ht0 : t ≠ 0) {m : ℕ} {p q : Qbar[X]} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m) :
    aeval t p / aeval t q = aeval t⁻¹ (reflect m p) / aeval t⁻¹ (reflect m q) := by
  rw [← aeval_reflect t ht0 m p hp, ← aeval_reflect t ht0 m q hq, mul_div_mul_right _ _ (pow_ne_zero _ ht0)]

theorem reflect_eval_zero (p : Qbar[X]) (m : ℕ) : (reflect m p).eval 0 = p.coeff m := by
  rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]

theorem point_of_centred_inf {v : Place Ω} {t : Ω} (ht : Transcendental Qbar t) (hv : v.1 t⁻¹ < 1)
    {m : ℕ} {p q : Qbar[X]} (hp : p.natDegree ≤ m) (hqd : q.natDegree ≤ m) (hq : q ≠ 0)
    (hm : p.coeff m ≠ 0 ∨ q.coeff m ≠ 0) {c : Qbar}
    (hc : v.1 (aeval t p / aeval t q - algebraMap Qbar Ω c) < 1) : q.coeff m ≠ 0 ∧ p.coeff m = c * q.coeff m := by
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hle : v.1 (aeval t p / aeval t q) ≤ 1 := by
    have : aeval t p / aeval t q = (aeval t p / aeval t q - algebraMap Qbar Ω c) + algebraMap Qbar Ω c := by ring
    rw [this]; exact (v.1.map_add _ _).trans (max_le hc.le (v_const v c))
  have hqm : q.coeff m ≠ 0 := fun h0 =>
    absurd hle (not_le.2 (pole_infinite ht hv hp hqd hq (hm.resolve_right (not_not.2 h0)) h0))
  refine ⟨hqm, ?_⟩
  have hv' : v.1 (t⁻¹ - algebraMap Qbar Ω 0) < 1 := by simpa using hv
  have h2 := val_at (p := reflect m p) (q := reflect m q) hv' (by rwa [reflect_eval_zero])
  rw [reflect_eval_zero, reflect_eval_zero, ← div_reflect ht0 hp hqd] at h2
  have h3 : v.1 (algebraMap Qbar Ω (p.coeff m / q.coeff m - c)) < 1 := by
    have : algebraMap Qbar Ω (p.coeff m / q.coeff m - c) =
        (aeval t p / aeval t q - algebraMap Qbar Ω c) - (aeval t p / aeval t q - algebraMap Qbar Ω (p.coeff m / q.coeff m)) := by
      rw [map_sub]; ring
    rw [this]; exact lt_of_le_of_lt (v.1.map_sub _ _) (max_lt hc h2)
  by_contra hne
  have : p.coeff m / q.coeff m - c ≠ 0 := by
    intro h; apply hne; field_simp at h; linear_combination h
  rw [v.2.2 _ this] at h3; exact lt_irrefl 1 h3

theorem centred_of_point {v : Place Ω} {t : Ω} {β : Qbar} (hv : v.1 (t - algebraMap Qbar Ω β) < 1)
    {p q : Qbar[X]} {c : Qbar} (hq : q.eval β ≠ 0) (hp : p.eval β = c * q.eval β) :
    v.1 (aeval t p / aeval t q - algebraMap Qbar Ω c) < 1 := by
  have := val_at (p := p) hv hq
  rwa [hp, mul_div_cancel_right₀ _ hq] at this

theorem centred_of_point_inf {v : Place Ω} {t : Ω} (ht : Transcendental Qbar t) (hv : v.1 t⁻¹ < 1)
    {m : ℕ} {p q : Qbar[X]} (hp : p.natDegree ≤ m) (hqd : q.natDegree ≤ m) {c : Qbar}
    (hq : q.coeff m ≠ 0) (hpc : p.coeff m = c * q.coeff m) :
    v.1 (aeval t p / aeval t q - algebraMap Qbar Ω c) < 1 := by
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hv' : v.1 (t⁻¹ - algebraMap Qbar Ω 0) < 1 := by simpa using hv
  have := centred_of_point (p := reflect m p) (q := reflect m q) (c := c) hv' (by rwa [reflect_eval_zero])
    (by rw [reflect_eval_zero, reflect_eval_zero, hpc])
  rwa [← div_reflect ht0 hp hqd] at this

end Pts

theorem galois_eval (σ : Qbar ≃ₐ[ℚ] Qbar) (p : ℤ[X]) (t : Qbar) :
    σ ((mapQbar p).eval t) = (mapQbar p).eval (σ t) := by
  rw [mapQbar, eval_map, eval_map]
  have := hom_eval₂ p (Int.castRingHom Qbar) (σ : Qbar →+* Qbar) t
  rw [RingHom.ext_int ((σ : Qbar →+* Qbar).comp (Int.castRingHom Qbar)) (Int.castRingHom Qbar)] at this
  exact this

theorem hev_rat (p : ℤ[X]) {m : ℕ} (hp : p.natDegree ≤ m) (q : ℚ) :
    ((hev p m q.num (q.den : ℤ) : ℤ) : Qbar) = (mapQbar p).eval (ψ q) * ((q.den : Qbar)) ^ m := by
  have h := hev_map (Int.castRingHom Qbar) p m q.num (q.den : ℤ)
  simp only [eq_intCast] at h
  rw [← h, hev_eval _ (natDegree_map_le.trans hp) _ _ (by simp [q.den_nz])]
  congr 1
  rw [mapQbar]; congr 1
  rw [show ψ q = (q : Qbar) from eq_ratCast ψ q, Rat.cast_def]; simp

/-- **(B3) `LiftNonsingular`.** -/
theorem liftNonsingular : LiftNonsingular := by
  intro f hf _ hdy w hw hon hbir a b hns
  classical
  obtain ⟨⟨had, hbd, ham, hb0, hco⟩, ⟨had', hbd', ham', hb0', hco'⟩⟩ := hw
  set G := toQbar f with hGdef
  set A1 := mapQbar w.a
  set B1 := mapQbar w.b
  set A2 := mapQbar w.a'
  set B2 := mapQbar w.b'
  have hinjZ : Function.Injective (Int.castRingHom Qbar) := RingHom.injective_int _
  have hB1 : B1 ≠ 0 := (Polynomial.map_ne_zero_iff hinjZ).2 hb0
  have hB2 : B2 ≠ 0 := (Polynomial.map_ne_zero_iff hinjZ).2 hb0'
  have hc1 : IsCoprime A1 B1 := coprime_mapQbar hco
  have hc2 : IsCoprime A2 B2 := coprime_mapQbar hco'
  have hA1d : A1.natDegree ≤ w.m := natDegree_map_le.trans had
  have hB1d : B1.natDegree ≤ w.m := natDegree_map_le.trans hbd
  have hA2d : A2.natDegree ≤ w.m' := natDegree_map_le.trans had'
  have hB2d : B2.natDegree ≤ w.m' := natDegree_map_le.trans hbd'
  have hm1 : A1.coeff w.m ≠ 0 ∨ B1.coeff w.m ≠ 0 := by
    simpa [A1, B1, mapQbar, coeff_map] using ham
  have hm2 : A2.coeff w.m' ≠ 0 ∨ B2.coeff w.m' ≠ 0 := by
    simpa [A2, B2, mapQbar, coeff_map] using ham'
  -- the parametrisation over `ℚ̄`, as function-field data
  set P' : RatFunc Qbar := algebraMap Qbar[X] (RatFunc Qbar) A1 / algebraMap Qbar[X] (RatFunc Qbar) B1
    with hP'def
  set Q' : RatFunc Qbar := algebraMap Qbar[X] (RatFunc Qbar) A2 / algebraMap Qbar[X] (RatFunc Qbar) B2
    with hQ'def
  have hPP : Phi w.P = P' := Phi_ratOf _ _
  have hQQ : Phi w.Q = Q' := Phi_ratOf _ _
  have hF' : MvPolynomial.aeval ![P', Q'] G = 0 := by
    rw [← hPP, ← hQQ, hGdef, ← Phi_aeval]
    rw [show MvPolynomial.aeval ![w.P, w.Q] (toQ f) = 0 from hon, map_zero]
  have hgen' : Qbar⟮P', Q'⟯ = ⊤ := by rw [← hPP, ← hQQ]; exact gen_bar _ _ hbir
  haveI : Fact (Irreducible G) := ⟨hf⟩
  have hyG : 1 ≤ G.degreeOf 1 := by
    rw [hGdef, toQbar, MvPolynomial.degreeOf_def, MvPolynomial.degrees_map_of_injective _ hinjZ]
    rwa [MvPolynomial.degreeOf_def] at hdy
  have hx₀ := transcendental_x (G := G) hyG
  have hd := toPP_natDegree_ne_zero hf.ne_zero _ _ hx₀ (aeval_G (G := G))
  have hx' := transcendental_first hf hd P' Q' hgen' hF'
  obtain ⟨e, hex, hey⟩ := ff_unique hf _ _ P' Q' hx₀ (adjoin_eq_top (G := G)) (aeval_G (G := G)) hx' hgen' hF'
  -- the kernel of `ℚ̄[X₀,X₁] → ℚ̄(T)` is `(G)`
  have hker : ∀ H : MvPolynomial (Fin 2) Qbar, MvPolynomial.aeval ![P', Q'] H = 0 → G ∣ H := by
    intro H hH
    rw [← toFF_eq_zero_iff]
    have h1 : e (toFF G H) = MvPolynomial.aeval ![P', Q'] H := by
      rw [toFF_eq_aeval]
      rw [show (e : FF G → RatFunc Qbar) = ((e : FF G →ₐ[Qbar] RatFunc Qbar) : FF G → RatFunc Qbar) from rfl,
        MvPolynomial.comp_aeval_apply]
      have hv : (fun i => (e : FF G →ₐ[Qbar] RatFunc Qbar)
          (![toFF G (MvPolynomial.X 0), toFF G (MvPolynomial.X 1)] i)) = ![P', Q'] := by
        funext i; fin_cases i <;> simp [hex, hey]
      rw [hv]
    rw [hH] at h1
    exact e.injective (h1.trans (map_zero e).symm)
  -- the point over `ℚ̄`
  set α : Qbar := ψ a
  set β : Qbar := ψ b
  obtain ⟨hP0, hns0⟩ := hns
  have hGα : MvPolynomial.eval ![α, β] G = 0 := by rw [hGdef, toQbar_eq, eval_map_rat, hP0, map_zero]
  have hnsα : MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 0 G) ≠ 0 ∨
      MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 1 G) ≠ 0 := by
    rw [hGdef, toQbar_eq, MvPolynomial.pderiv_map, MvPolynomial.pderiv_map, eval_map_rat, eval_map_rat]
    rcases hns0 with h | h
    · left; exact (_root_.map_ne_zero ψ).2 h
    · right; exact (_root_.map_ne_zero ψ).2 h
  -- `w523590` for `ℚ̄(T)`
  obtain ⟨Cst, -, -⟩ := w439130.w845435.w973904 G P' Q' 0 hx' hgen' hF' hf
  haveI : w563048.V.w523590 Qbar (RatFunc Qbar) := ⟨⟨Cst.t, Cst.transcendental, Cst.finite⟩⟩
  have hT : Transcendental Qbar (RatFunc.X : RatFunc Qbar) := RatFunc.transcendental_X
  have hP'e : P' = aeval RatFunc.X A1 / aeval RatFunc.X B1 := by
    rw [hP'def, algebraMap_eq_aeval, algebraMap_eq_aeval]
  have hQ'e : Q' = aeval RatFunc.X A2 / aeval RatFunc.X B2 := by
    rw [hQ'def, algebraMap_eq_aeval, algebraMap_eq_aeval]
  -- a place centred at `(α, β)`
  obtain ⟨v₀, hv₀P, hv₀Q⟩ : ∃ v : Place (RatFunc Qbar),
      v.1 (P' - algebraMap Qbar _ α) < 1 ∧ v.1 (Q' - algebraMap Qbar _ β) < 1 := by
    set A : Subalgebra Qbar (RatFunc Qbar) := Algebra.adjoin Qbar {P', Q'}
    have hPA : P' ∈ A := Algebra.subset_adjoin (by simp)
    have hQA : Q' ∈ A := Algebra.subset_adjoin (by simp)
    set g₁ : A := ⟨P' - algebraMap Qbar _ α, A.sub_mem hPA (A.algebraMap_mem α)⟩
    set g₂ : A := ⟨Q' - algebraMap Qbar _ β, A.sub_mem hQA (A.algebraMap_mem β)⟩
    set I : Ideal A := Ideal.span {g₁, g₂}
    have hI0 : I ≠ ⊥ := by
      intro h
      have hg : g₁ ∈ I := Ideal.subset_span (by simp)
      rw [h, Ideal.mem_bot] at hg
      have := congrArg Subtype.val hg
      exact hx' (sub_eq_zero.1 this ▸ isAlgebraic_algebraMap α)
    have hrange : ∀ z ∈ A, ∃ W : MvPolynomial (Fin 2) Qbar, MvPolynomial.aeval ![P', Q'] W = z := by
      intro z hz
      have : A = (MvPolynomial.aeval ![P', Q']).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval, Matrix.range_cons_cons_empty]
      rw [this] at hz
      exact hz
    have hI1 : I ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ I := h ▸ Submodule.mem_top
      obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 h1
      have hc' := congrArg Subtype.val hc
      obtain ⟨W₁, hW₁⟩ := hrange _ c₁.2
      obtain ⟨W₂, hW₂⟩ := hrange _ c₂.2
      set H := W₁ * (MvPolynomial.X 0 - MvPolynomial.C α) + W₂ * (MvPolynomial.X 1 - MvPolynomial.C β) - 1
      have hH : MvPolynomial.aeval ![P', Q'] H = 0 := by
        simp only [H, map_sub, map_add, map_mul, hW₁, hW₂, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_one]
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one, g₁, g₂] at hc'
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hc']; ring
      obtain ⟨K, hK⟩ := hker H hH
      have := congrArg (MvPolynomial.eval ![α, β]) hK
      simp [H, hGα] at this
    obtain ⟨v, -, hv⟩ := w563048.V.w990304 (k := Qbar) (F := RatFunc Qbar) A I hI0 hI1
    exact ⟨v, hv g₁ (Ideal.subset_span (by simp)), hv g₂ (Ideal.subset_span (by simp))⟩
  -- the points of `ℙ¹(ℚ̄)` over `(α, β)`
  let Fin_ : Qbar → Prop := fun t₀ => B1.eval t₀ ≠ 0 ∧ A1.eval t₀ = α * B1.eval t₀ ∧
    B2.eval t₀ ≠ 0 ∧ A2.eval t₀ = β * B2.eval t₀
  let Inf_ : Prop := B1.coeff w.m ≠ 0 ∧ A1.coeff w.m = α * B1.coeff w.m ∧
    B2.coeff w.m' ≠ 0 ∧ A2.coeff w.m' = β * B2.coeff w.m'
  have hTinv : Transcendental Qbar (RatFunc.X⁻¹ : RatFunc Qbar) := fun h => hT (IsAlgebraic.inv_iff.1 h)
  have hcen : ∀ u : Place (RatFunc Qbar), u.1 (P' - algebraMap Qbar _ α) < 1 →
      u.1 (Q' - algebraMap Qbar _ β) < 1 → ∀ u' : Place (RatFunc Qbar), u'.1 (P' - algebraMap Qbar _ α) < 1 →
      u'.1 (Q' - algebraMap Qbar _ β) < 1 → u = u' := fun u h1 h2 u' h1' h2' =>
    placeUnique G (RatFunc Qbar) P' Q' hx' hgen' hF' α β hGα hnsα u u' h1 h2 h1' h2'
  have hplaceFin : ∀ t₀, Fin_ t₀ → ∃ u : Place (RatFunc Qbar), u.1 (RatFunc.X - algebraMap Qbar _ t₀) < 1 ∧
      u.1 (P' - algebraMap Qbar _ α) < 1 ∧ u.1 (Q' - algebraMap Qbar _ β) < 1 := by
    intro t₀ ⟨h1, h2, h3, h4⟩
    obtain ⟨u, hu⟩ := w563048.V.w141057 (k := Qbar) (F := RatFunc Qbar) hT t₀
    exact ⟨u, hu, by rw [hP'e]; exact centred_of_point hu h1 h2, by rw [hQ'e]; exact centred_of_point hu h3 h4⟩
  have hplaceInf : Inf_ → ∃ u : Place (RatFunc Qbar), u.1 (RatFunc.X⁻¹) < 1 ∧
      u.1 (P' - algebraMap Qbar _ α) < 1 ∧ u.1 (Q' - algebraMap Qbar _ β) < 1 := by
    intro ⟨h1, h2, h3, h4⟩
    obtain ⟨u, hu⟩ := w563048.V.w141057 (k := Qbar) (F := RatFunc Qbar) hTinv 0
    rw [map_zero, sub_zero] at hu
    exact ⟨u, hu, by rw [hP'e]; exact centred_of_point_inf hT hu hA1d hB1d h1 h2,
      by rw [hQ'e]; exact centred_of_point_inf hT hu hA2d hB2d h3 h4⟩
  have hXgt : ∀ u : Place (RatFunc Qbar), u.1 (RatFunc.X⁻¹) < 1 → 1 < u.1 RatFunc.X := by
    intro u hu
    have hX0 : (RatFunc.X : RatFunc Qbar) ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)
    rwa [map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hX0))] at hu
  have huniq : ∀ t₁ t₂, Fin_ t₁ → Fin_ t₂ → t₁ = t₂ := by
    intro t₁ t₂ h1 h2
    obtain ⟨u₁, hu₁, hu₁P, hu₁Q⟩ := hplaceFin t₁ h1
    obtain ⟨u₂, hu₂, hu₂P, hu₂Q⟩ := hplaceFin t₂ h2
    have hEq := hcen u₁ hu₁P hu₁Q u₂ hu₂P hu₂Q
    rw [← hEq] at hu₂
    by_contra hne
    have h := v_sub_ne u₁ RatFunc.X (Ne.symm hne) hu₂
    rw [h] at hu₁; exact lt_irrefl 1 hu₁
  have hnotboth : ∀ t₁, Fin_ t₁ → Inf_ → False := by
    intro t₁ h1 h2
    obtain ⟨u₁, hu₁, hu₁P, hu₁Q⟩ := hplaceFin t₁ h1
    obtain ⟨u₂, hu₂, hu₂P, hu₂Q⟩ := hplaceInf h2
    have := hcen u₁ hu₁P hu₁Q u₂ hu₂P hu₂Q
    have h1' := v_le_one_of u₁ RatFunc.X hu₁
    rw [this] at h1'
    exact absurd h1' (not_le.2 (hXgt u₂ hu₂))
  -- the point of `v₀`
  have hpt : (∃ t₀, Fin_ t₀) ∨ Inf_ := by
    by_cases hX : 1 < v₀.1 RatFunc.X
    · right
      have hX0 : (RatFunc.X : RatFunc Qbar) ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)
      have hinv : v₀.1 (RatFunc.X⁻¹) < 1 := by
        rw [map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hX0))]; exact hX
      obtain ⟨h1, h2⟩ := point_of_centred_inf hT hinv hA1d hB1d hB1 hm1 (by rw [← hP'e]; exact hv₀P)
      obtain ⟨h3, h4⟩ := point_of_centred_inf hT hinv hA2d hB2d hB2 hm2 (by rw [← hQ'e]; exact hv₀Q)
      exact ⟨h1, h2, h3, h4⟩
    · left
      push Not at hX
      set N := A1 - C α * B1
      have hN0 : N ≠ 0 := by
        intro h
        have : P' = algebraMap Qbar _ α := by
          rw [hP'e, div_eq_iff (fun h0 => hB1 (transcendental_iff_injective.1 hT (by simpa using h0)))]
          have := congrArg (aeval (RatFunc.X : RatFunc Qbar)) h
          simp only [N, map_sub, map_mul, aeval_C, map_zero] at this
          linear_combination this
        exact hx' (this ▸ isAlgebraic_algebraMap α)
      have hvN : v₀.1 (aeval RatFunc.X N) < 1 := by
        have hB1t : aeval (RatFunc.X : RatFunc Qbar) B1 ≠ 0 :=
          fun h0 => hB1 (transcendental_iff_injective.1 hT (by simpa using h0))
        have : aeval RatFunc.X N = (P' - algebraMap Qbar _ α) * aeval RatFunc.X B1 := by
          rw [hP'e]; simp only [N, map_sub, map_mul, aeval_C]; field_simp
        rw [this, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (v_aeval_le v₀ hX _)) hv₀P
      have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := N))
      obtain ⟨t₀, -, ht₀⟩ : ∃ t₀ ∈ N.roots, v₀.1 (RatFunc.X - algebraMap Qbar _ t₀) < 1 := by
        by_contra hall
        push Not at hall
        have hprod : v₀.1 (aeval RatFunc.X N) = 1 := by
          rw [← hsplit, map_mul, aeval_C, map_mul, v₀.2.2 _ (leadingCoeff_ne_zero.2 hN0), one_mul,
            map_multiset_prod, Multiset.map_map, map_multiset_prod, Multiset.map_map]
          refine Multiset.prod_eq_one fun z hz => ?_
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hz
          simp only [Function.comp_apply, map_sub, aeval_X, aeval_C]
          exact le_antisymm (by
            have : RatFunc.X - algebraMap Qbar (RatFunc Qbar) r = RatFunc.X + algebraMap Qbar _ (-r) := by
              rw [map_neg]; ring
            rw [this]; exact (v₀.1.map_add _ _).trans (max_le hX (v_const v₀ _))) (hall r hr)
        rw [hprod] at hvN; exact lt_irrefl 1 hvN
      obtain ⟨h1, h2⟩ := point_of_centred hT ht₀ hc1 hB1 (by rw [← hP'e]; exact hv₀P)
      obtain ⟨h3, h4⟩ := point_of_centred hT ht₀ hc2 hB2 (by rw [← hQ'e]; exact hv₀Q)
      exact ⟨t₀, h1, h2, h3, h4⟩
  rcases hpt with ⟨t₀, ht₀⟩ | hinf
  · -- the point is Galois-fixed, hence rational
    have hfix : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, σ t₀ = t₀ := by
      intro σ
      apply huniq _ _ _ ht₀
      obtain ⟨h1, h2, h3, h4⟩ := ht₀
      have hσα : σ α = α := σ.commutes a
      have hσβ : σ β = β := σ.commutes b
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← galois_eval]; exact (_root_.map_ne_zero σ).2 h1
      · rw [← galois_eval, ← galois_eval, h2, map_mul, hσα]
      · rw [← galois_eval]; exact (_root_.map_ne_zero σ).2 h3
      · rw [← galois_eval, ← galois_eval, h4, map_mul, hσβ]
    obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed t₀).2 hfix
    obtain ⟨h1, h2, h3, h4⟩ := ht₀
    have hden : ((q.den : Qbar)) ^ w.m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 q.den_nz)
    have hden' : ((q.den : Qbar)) ^ w.m' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 q.den_nz)
    refine ⟨q.num, q.den, Int.isCoprime_iff_gcd_eq_one.2 q.reduced, ?_, ?_, ?_, ?_⟩
    · intro h
      have := hev_rat w.b hbd q
      rw [h, Int.cast_zero, hq] at this
      exact mul_ne_zero h1 hden this.symm
    · intro h
      have := hev_rat w.b' hbd' q
      rw [h, Int.cast_zero, hq] at this
      exact mul_ne_zero h3 hden' this.symm
    · apply ψ.injective
      rw [map_mul, map_intCast, map_intCast, hev_rat w.a had, hev_rat w.b hbd, hq]
      change A1.eval t₀ * _ = α * (B1.eval t₀ * _)
      rw [h2]; ring
    · apply ψ.injective
      rw [map_mul, map_intCast, map_intCast, hev_rat w.a' had', hev_rat w.b' hbd', hq]
      change A2.eval t₀ * _ = β * (B2.eval t₀ * _)
      rw [h4]; ring
  · -- the point `T = ∞`: `(u, v) = (1, 0)`
    obtain ⟨h1, h2, h3, h4⟩ := hinf
    simp only [A1, B1, A2, B2, mapQbar, coeff_map, eq_intCast] at h1 h2 h3 h4
    refine ⟨1, 0, isCoprime_one_left, ?_, ?_, ?_, ?_⟩
    · rw [hev_one_zero]; exact fun h => h1 (by rw [h, Int.cast_zero])
    · rw [hev_one_zero]; exact fun h => h3 (by rw [h, Int.cast_zero])
    · rw [hev_one_zero, hev_one_zero]
      apply ψ.injective
      rw [map_mul, map_intCast, map_intCast]; exact h2
    · rw [hev_one_zero, hev_one_zero]
      apply ψ.injective
      rw [map_mul, map_intCast, map_intCast]; exact h4

end Smale5B

theorem Smale5.liftNonsingular_proof : Smale5.LiftNonsingular := Smale5B.liftNonsingular
