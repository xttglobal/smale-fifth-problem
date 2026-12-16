/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Forms
import Smale5.GaussNonsplit

/-!
# Step D6: the divisibility and congruence argument

For a parametrisation `w` in lowest terms whose denominator forms factor through at most two
"pole forms" (Lemma 2.7), the existence of `(u, v) ∈ ℤ²` with `B(u,v), B'(u,v) ≠ 0`,
`B(u,v) ∣ A(u,v)`, `B'(u,v) ∣ A'(u,v)` is equivalent to a finite search over bounded values
`k₁, k₂` of the pole forms and residue classes modulo `M = B(u,v) B'(u,v)`, each followed by one
binary quadratic Diophantine question (`BQ.Solvable`). That question is decided by `D6Data.sysDec`:
linear Diophantine systems, or Theorem B's procedure `Gauss.Dec` (under Gauss's theorem (G)) for one
irreducible quadratic pole form.
-/

noncomputable section

open Polynomial

namespace Smale5

/-- A binary quadratic polynomial `A x² + B xy + C y² + D x + E y + F` with integer coefficients. -/
structure BQ where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  E : ℤ
  F : ℤ

namespace BQ

/-- Value at `(x, y)`. -/
def eval (q : BQ) (x y : ℤ) : ℤ := q.A * x ^ 2 + q.B * x * y + q.C * y ^ 2 + q.D * x + q.E * y + q.F

/-- The coefficient vector. -/
def coeffs (q : BQ) : Fin 6 → ℤ := ![q.A, q.B, q.C, q.D, q.E, q.F]

/-- `q = 0` has a solution in `ℤ²`. -/
def Solvable (q : BQ) : Prop := ∃ x y : ℤ, q.eval x y = 0

lemma solvable_iff (q : BQ) : q.Solvable ↔ BQPred q.coeffs := by
  simp [Solvable, BQPred, coeffs, eval]

/-- `q` has no quadratic part. -/
def IsLinear (q : BQ) : Prop := q.A = 0 ∧ q.B = 0 ∧ q.C = 0

/-- The substitution `x = u₀ + M X`, `y = v₀ + M Y`. -/
def subst (q : BQ) (u0 v0 M : ℤ) : BQ :=
  ⟨q.A * M ^ 2, q.B * M ^ 2, q.C * M ^ 2, (2 * q.A * u0 + q.B * v0 + q.D) * M,
    (q.B * u0 + 2 * q.C * v0 + q.E) * M, q.eval u0 v0⟩

lemma eval_subst (q : BQ) (u0 v0 M x y : ℤ) :
    (q.subst u0 v0 M).eval x y = q.eval (u0 + M * x) (v0 + M * y) := by
  simp only [subst, eval]; ring

lemma IsLinear.subst {q : BQ} (h : q.IsLinear) (u0 v0 M : ℤ) : (q.subst u0 v0 M).IsLinear := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [BQ.subst, IsLinear, h1, h2, h3]

/-- `q - k`. -/
def subK (q : BQ) (k : ℤ) : BQ := ⟨q.A, q.B, q.C, q.D, q.E, q.F - k⟩

lemma eval_subK (q : BQ) (k x y : ℤ) : (q.subK k).eval x y = q.eval x y - k := by
  simp only [subK, eval]; ring

lemma IsLinear.subK {q : BQ} (h : q.IsLinear) (k : ℤ) : (q.subK k).IsLinear := h

/-- `p² + q²` for linear `p, q`. -/
def sumSq (p q : BQ) : BQ :=
  ⟨p.D ^ 2 + q.D ^ 2, 2 * (p.D * p.E + q.D * q.E), p.E ^ 2 + q.E ^ 2, 2 * (p.D * p.F + q.D * q.F),
    2 * (p.E * p.F + q.E * q.F), p.F ^ 2 + q.F ^ 2⟩

lemma eval_sumSq {p q : BQ} (hp : p.IsLinear) (hq : q.IsLinear) (x y : ℤ) :
    (sumSq p q).eval x y = p.eval x y ^ 2 + q.eval x y ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨h4, h5, h6⟩ := hq
  simp only [sumSq, eval, h1, h2, h3, h4, h5, h6]; ring

/-- The zero polynomial (always solvable). -/
def zero : BQ := ⟨0, 0, 0, 0, 0, 0⟩

lemma eval_zero (x y : ℤ) : zero.eval x y = 0 := by simp [zero, eval]

end BQ

/-- Factorisation data for the denominator forms of a parametrisation (Lemma 2.7): one or two
integer "pole forms" `L₁, L₂` (linear or quadratic binary forms, as `BQ`s), exponents, and
rational constants, with `B = c L₁^{e₁} L₂^{e₂}` and `B' = c' L₁^{e₁'} L₂^{e₂'}` as functions on
`ℤ²`. -/
structure D6Data where
  L₁ : BQ
  L₂ : BQ
  e₁ : ℕ
  e₂ : ℕ
  e₁' : ℕ
  e₂' : ℕ
  c : ℚ
  c' : ℚ

namespace D6Data

/-- `D` describes the denominators of `w`, and has one of the shapes of Lemma 2.7: no pole form,
one pole form (`L₂` unused), or two linear pole forms. -/
def Valid (w : IParam) (D : D6Data) : Prop :=
  D.c ≠ 0 ∧ D.c' ≠ 0 ∧
  (∀ u v : ℤ, ((hev w.b w.m u v : ℤ) : ℚ) = D.c * (D.L₁.eval u v : ℚ) ^ D.e₁ * (D.L₂.eval u v : ℚ) ^ D.e₂) ∧
  (∀ u v : ℤ,
    ((hev w.b' w.m' u v : ℤ) : ℚ) = D.c' * (D.L₁.eval u v : ℚ) ^ D.e₁' * (D.L₂.eval u v : ℚ) ^ D.e₂') ∧
  (D.e₂ + D.e₂' = 0 ∨ (D.L₁.IsLinear ∧ D.L₂.IsLinear ∧ 1 ≤ D.e₁ + D.e₁'))

/-- The one binary quadratic equation in `(U, V)` expressing `Lⱼ(u₀ + M U, v₀ + M V) = kⱼ` for the
pole forms in use. -/
def sys (D : D6Data) (k₁ k₂ u0 v0 M : ℤ) : BQ :=
  if D.e₂ + D.e₂' = 0 then
    (if D.e₁ + D.e₁' = 0 then BQ.zero else (D.L₁.subst u0 v0 M).subK k₁)
  else BQ.sumSq ((D.L₁.subst u0 v0 M).subK k₁) ((D.L₂.subst u0 v0 M).subK k₂)

/-- The bound for the values of the pole forms: `⌈R₁/|c|⌉ + ⌈R₂/|c'|⌉ + 1`. -/
def kBound (w : IParam) (D : D6Data) : ℤ :=
  ⌈(resBound w.a w.b w.m : ℚ) / |D.c|⌉ + ⌈(resBound w.a' w.b' w.m' : ℚ) / |D.c'|⌉ + 1

/-- **Step D6, the finite check.** Values `k₁, k₂` of the pole forms in `[-K, K] ∖ {0}`; the
resulting denominators `β, β'`; a residue class `(u₀, v₀)` modulo `M = ββ'` passing the two
divisibility tests; and solvability of the binary quadratic equation for that class. -/
def Check (w : IParam) (D : D6Data) : Prop :=
  ∃ k₁ ∈ Finset.Icc (-kBound w D) (kBound w D), ∃ k₂ ∈ Finset.Icc (-kBound w D) (kBound w D),
    k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ β β' : ℤ, β ≠ 0 ∧ β' ≠ 0 ∧
      (β : ℚ) = D.c * (k₁ : ℚ) ^ D.e₁ * (k₂ : ℚ) ^ D.e₂ ∧
      (β' : ℚ) = D.c' * (k₁ : ℚ) ^ D.e₁' * (k₂ : ℚ) ^ D.e₂' ∧
      ∃ u0 ∈ Finset.Ico 0 |β * β'|, ∃ v0 ∈ Finset.Ico 0 |β * β'|,
        β ∣ hev w.a w.m u0 v0 ∧ β' ∣ hev w.a' w.m' u0 v0 ∧
        (D.sys k₁ k₂ u0 v0 (β * β')).Solvable

end D6Data

/-- `P` and `Q` take integer values at a common point of `ℙ¹(ℚ)` where both are regular. -/
def IntValues (w : IParam) : Prop :=
  ∃ u v : ℤ, hev w.b w.m u v ≠ 0 ∧ hev w.b' w.m' u v ≠ 0 ∧
    hev w.b w.m u v ∣ hev w.a w.m u v ∧ hev w.b' w.m' u v ∣ hev w.a' w.m' u v

namespace D6Data

/-- On the solutions of `sys`, the pole forms in use take the values `k₁, k₂`; hence the
denominators take the values `c k₁^{e₁} k₂^{e₂}` and `c' k₁^{e₁'} k₂^{e₂'}`. -/
lemma values_of_sys {w : IParam} {D : D6Data} (hD : D.Valid w) {k₁ k₂ u0 v0 M U V : ℤ}
    (hs : (D.sys k₁ k₂ u0 v0 M).eval U V = 0) :
    ((hev w.b w.m (u0 + M * U) (v0 + M * V) : ℤ) : ℚ) = D.c * (k₁ : ℚ) ^ D.e₁ * (k₂ : ℚ) ^ D.e₂ ∧
    ((hev w.b' w.m' (u0 + M * U) (v0 + M * V) : ℤ) : ℚ) =
      D.c' * (k₁ : ℚ) ^ D.e₁' * (k₂ : ℚ) ^ D.e₂' := by
  obtain ⟨-, -, hB, hB', hshape⟩ := hD
  rw [hB, hB']
  unfold sys at hs
  split_ifs at hs with h2 h1
  · have e₁ : D.e₁ = 0 := by omega
    have e₁' : D.e₁' = 0 := by omega
    have e₂ : D.e₂ = 0 := by omega
    have e₂' : D.e₂' = 0 := by omega
    simp [e₁, e₁', e₂, e₂']
  · have e₂ : D.e₂ = 0 := by omega
    have e₂' : D.e₂' = 0 := by omega
    rw [BQ.eval_subK, BQ.eval_subst] at hs
    have : D.L₁.eval (u0 + M * U) (v0 + M * V) = k₁ := by linarith
    simp [e₂, e₂', this]
  · rcases hshape with h | ⟨hl1, hl2, -⟩
    · exact absurd h h2
    rw [BQ.eval_sumSq ((hl1.subst _ _ _).subK _) ((hl2.subst _ _ _).subK _), BQ.eval_subK,
      BQ.eval_subK, BQ.eval_subst, BQ.eval_subst] at hs
    have s1 := sq_nonneg (D.L₁.eval (u0 + M * U) (v0 + M * V) - k₁)
    have s2 := sq_nonneg (D.L₂.eval (u0 + M * U) (v0 + M * V) - k₂)
    have ha : D.L₁.eval (u0 + M * U) (v0 + M * V) = k₁ :=
      sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith))
    have hb : D.L₂.eval (u0 + M * U) (v0 + M * V) = k₂ :=
      sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith))
    simp [ha, hb]

/-- **Soundness of D6.** -/
theorem intValues_of_check {w : IParam} {D : D6Data} (hD : D.Valid w) (h : D.Check w) :
    IntValues w := by
  obtain ⟨k₁, -, k₂, -, -, -, β, β', hβ, hβ', eβ, eβ', u0, -, v0, -, hd, hd', U, V, hs⟩ := h
  have hv := values_of_sys hD hs
  set M := β * β'
  set u := u0 + M * U
  set v := v0 + M * V
  have hBu : hev w.b w.m u v = β := by exact_mod_cast hv.1.trans eβ.symm
  have hBu' : hev w.b' w.m' u v = β' := by exact_mod_cast hv.2.trans eβ'.symm
  have hcu : u ≡ u0 [ZMOD M] := by
    simp only [u, Int.ModEq, Int.add_mul_emod_self_left]
  have hcv : v ≡ v0 [ZMOD M] := by
    simp only [v, Int.ModEq, Int.add_mul_emod_self_left]
  refine ⟨u, v, by rw [hBu]; exact hβ, by rw [hBu']; exact hβ', ?_, ?_⟩
  · rw [hBu]
    have h1 : M ∣ hev w.a w.m u0 v0 - hev w.a w.m u v := (hev_modEq w.a w.m hcu hcv).dvd
    have h2 := dvd_sub hd ((dvd_mul_right β β').trans h1)
    simpa using h2
  · rw [hBu']
    have h1 : M ∣ hev w.a' w.m' u0 v0 - hev w.a' w.m' u v := (hev_modEq w.a' w.m' hcu hcv).dvd
    have h2 := dvd_sub hd' ((dvd_mul_left β' β).trans h1)
    simpa using h2

/-- If `B = c x^e y^f ≠ 0` with integers `x, y` and `e ≥ 1`, then `x ≠ 0` and `|x| ≤ |B|/|c|`. -/
lemma aux_bound {B : ℤ} {c : ℚ} {x y : ℤ} {e f : ℕ} (hB : B ≠ 0) (hc : c ≠ 0)
    (h : (B : ℚ) = c * (x : ℚ) ^ e * (y : ℚ) ^ f) (he : 1 ≤ e) :
    x ≠ 0 ∧ (|x| : ℚ) ≤ |(B : ℚ)| / |c| := by
  have hx : x ≠ 0 := by
    rintro rfl
    apply hB
    exact_mod_cast (by rw [h]; simp [zero_pow (by omega : e ≠ 0)] : (B : ℚ) = 0)
  have hy : (1 : ℚ) ≤ |(y : ℚ)| ^ f := by
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · simp
    · have hy0 : y ≠ 0 := by
        rintro rfl
        apply hB
        exact_mod_cast (by rw [h]; simp [zero_pow hf.ne'] : (B : ℚ) = 0)
      exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs hy0)
  have hx1 : (1 : ℚ) ≤ |(x : ℚ)| := by exact_mod_cast Int.one_le_abs hx
  have hxe : |(x : ℚ)| ≤ |(x : ℚ)| ^ e := le_self_pow₀ hx1 (by omega)
  refine ⟨hx, ?_⟩
  rw [le_div_iff₀ (abs_pos.2 hc), h, abs_mul, abs_mul, abs_pow, abs_pow]
  have hc0 : 0 ≤ |c| := abs_nonneg c
  calc |(x : ℚ)| * |c| ≤ |(x : ℚ)| ^ e * |c| := by gcongr
    _ ≤ |(x : ℚ)| ^ e * |c| * |(y : ℚ)| ^ f := le_mul_of_one_le_right (by positivity) hy
    _ = |c| * |(x : ℚ)| ^ e * |(y : ℚ)| ^ f := by ring

/-- **Completeness of D6.** A coprime pair `(u, v)` at which `P, Q` are regular and integral is
found by the finite check. -/
theorem check_of_coprime {w : IParam} (hw : w.Reduced) {D : D6Data} (hD : D.Valid w) {u v : ℤ}
    (huv : IsCoprime u v) (hB : hev w.b w.m u v ≠ 0) (hB' : hev w.b' w.m' u v ≠ 0)
    (hd : hev w.b w.m u v ∣ hev w.a w.m u v) (hd' : hev w.b' w.m' u v ∣ hev w.a' w.m' u v) :
    D.Check w := by
  have hR := natAbs_hev_le_resBound hw.1 huv hd
  have hR' := natAbs_hev_le_resBound hw.2 huv hd'
  obtain ⟨hc, hc', hval, hval', hshape⟩ := hD
  set β := hev w.b w.m u v
  set β' := hev w.b' w.m' u v
  set ℓ₁ := D.L₁.eval u v
  set ℓ₂ := D.L₂.eval u v
  have eB : (β : ℚ) = D.c * (ℓ₁ : ℚ) ^ D.e₁ * (ℓ₂ : ℚ) ^ D.e₂ := hval u v
  have eB' : (β' : ℚ) = D.c' * (ℓ₁ : ℚ) ^ D.e₁' * (ℓ₂ : ℚ) ^ D.e₂' := hval' u v
  set K := kBound w D
  have hRq : |(β : ℚ)| / |D.c| ≤ (K : ℚ) := by
    have h1 : |(β : ℚ)| ≤ (resBound w.a w.b w.m : ℚ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hR
    have h2 : |(β : ℚ)| / |D.c| ≤ (resBound w.a w.b w.m : ℚ) / |D.c| := by gcongr
    have h3 : (0 : ℚ) ≤ ⌈(resBound w.a' w.b' w.m' : ℚ) / |D.c'|⌉ := by
      exact_mod_cast Int.ceil_nonneg (by positivity)
    simp only [K, kBound, Int.cast_add, Int.cast_one]
    linarith [Int.le_ceil ((resBound w.a w.b w.m : ℚ) / |D.c|)]
  have hRq' : |(β' : ℚ)| / |D.c'| ≤ (K : ℚ) := by
    have h1 : |(β' : ℚ)| ≤ (resBound w.a' w.b' w.m' : ℚ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hR'
    have h2 : |(β' : ℚ)| / |D.c'| ≤ (resBound w.a' w.b' w.m' : ℚ) / |D.c'| := by gcongr
    have h3 : (0 : ℚ) ≤ ⌈(resBound w.a w.b w.m : ℚ) / |D.c|⌉ := by
      exact_mod_cast Int.ceil_nonneg (by positivity)
    simp only [K, kBound, Int.cast_add, Int.cast_one]
    linarith [Int.le_ceil ((resBound w.a' w.b' w.m' : ℚ) / |D.c'|)]
  -- the value of a pole form in use is a nonzero integer of absolute value `≤ K`
  have use₁ : 1 ≤ D.e₁ + D.e₁' → ℓ₁ ≠ 0 ∧ |ℓ₁| ≤ K := by
    intro h
    rcases Nat.eq_zero_or_pos D.e₁ with h0 | h0
    · obtain ⟨hx, hb⟩ := aux_bound hB' hc' eB' (by omega)
      exact ⟨hx, by exact_mod_cast hb.trans hRq'⟩
    · obtain ⟨hx, hb⟩ := aux_bound hB hc eB h0
      exact ⟨hx, by exact_mod_cast hb.trans hRq⟩
  have use₂ : 1 ≤ D.e₂ + D.e₂' → ℓ₂ ≠ 0 ∧ |ℓ₂| ≤ K := by
    intro h
    rcases Nat.eq_zero_or_pos D.e₂ with h0 | h0
    · obtain ⟨hx, hb⟩ := aux_bound (x := ℓ₂) (y := ℓ₁) (e := D.e₂') (f := D.e₁') hB' hc'
        (by rw [eB']; ring) (by omega)
      exact ⟨hx, by exact_mod_cast hb.trans hRq'⟩
    · obtain ⟨hx, hb⟩ := aux_bound (x := ℓ₂) (y := ℓ₁) (e := D.e₂) (f := D.e₁) hB hc
        (by rw [eB]; ring) h0
      exact ⟨hx, by exact_mod_cast hb.trans hRq⟩
  have hK : 1 ≤ K := by
    have h1 : 0 ≤ ⌈(resBound w.a w.b w.m : ℚ) / |D.c|⌉ := Int.ceil_nonneg (by positivity)
    have h2 : 0 ≤ ⌈(resBound w.a' w.b' w.m' : ℚ) / |D.c'|⌉ := Int.ceil_nonneg (by positivity)
    simp only [K, kBound]; omega
  set k₁ : ℤ := if D.e₁ + D.e₁' = 0 then 1 else ℓ₁ with hk₁def
  set k₂ : ℤ := if D.e₂ + D.e₂' = 0 then 1 else ℓ₂ with hk₂def
  have hk₁ : k₁ ≠ 0 ∧ |k₁| ≤ K := by
    rw [hk₁def]; split_ifs with h
    · exact ⟨one_ne_zero, by simpa using hK⟩
    · exact use₁ (by omega)
  have hk₂ : k₂ ≠ 0 ∧ |k₂| ≤ K := by
    rw [hk₂def]; split_ifs with h
    · exact ⟨one_ne_zero, by simpa using hK⟩
    · exact use₂ (by omega)
  -- `kⱼ^{eⱼ} = ℓⱼ^{eⱼ}` for every exponent attached to `Lⱼ`
  have p₁ : ∀ n, n ≤ D.e₁ + D.e₁' → (k₁ : ℚ) ^ n = (ℓ₁ : ℚ) ^ n := by
    intro n hn; rw [hk₁def]; split_ifs with h
    · have : n = 0 := by omega
      simp [this]
    · rfl
  have p₂ : ∀ n, n ≤ D.e₂ + D.e₂' → (k₂ : ℚ) ^ n = (ℓ₂ : ℚ) ^ n := by
    intro n hn; rw [hk₂def]; split_ifs with h
    · have : n = 0 := by omega
      simp [this]
    · rfl
  have eβ : (β : ℚ) = D.c * (k₁ : ℚ) ^ D.e₁ * (k₂ : ℚ) ^ D.e₂ := by
    rw [eB, p₁ D.e₁ (by omega), p₂ D.e₂ (by omega)]
  have eβ' : (β' : ℚ) = D.c' * (k₁ : ℚ) ^ D.e₁' * (k₂ : ℚ) ^ D.e₂' := by
    rw [eB', p₁ D.e₁' (by omega), p₂ D.e₂' (by omega)]
  set M := β * β' with hM
  have hM0 : M ≠ 0 := mul_ne_zero hB hB'
  have hlt : ∀ x : ℤ, x % M < |β * β'| := fun x => by
    have := Int.emod_lt x hM0; rwa [Int.natCast_natAbs] at this
  refine ⟨k₁, Finset.mem_Icc.2 (abs_le.1 hk₁.2), k₂, Finset.mem_Icc.2 (abs_le.1 hk₂.2), hk₁.1,
    hk₂.1, β, β', hB, hB', eβ, eβ', u % M,
    Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hM0, hlt _⟩, v % M,
    Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hM0, hlt _⟩, ?_, ?_, u / M, v / M, ?_⟩
  · have h1 : M ∣ hev w.a w.m u v - hev w.a w.m (u % M) (v % M) :=
      (hev_modEq w.a w.m (Int.mod_modEq u M) (Int.mod_modEq v M)).dvd
    have h2 := dvd_sub hd ((dvd_mul_right β β').trans h1)
    simpa using h2
  · have h1 : M ∣ hev w.a' w.m' u v - hev w.a' w.m' (u % M) (v % M) :=
      (hev_modEq w.a' w.m' (Int.mod_modEq u M) (Int.mod_modEq v M)).dvd
    have h2 := dvd_sub hd' ((dvd_mul_left β' β).trans h1)
    simpa using h2
  · have eu : u % M + M * (u / M) = u := Int.emod_add_mul_ediv u M
    have ev : v % M + M * (v / M) = v := Int.emod_add_mul_ediv v M
    unfold sys
    split_ifs with h2 h1
    · exact BQ.eval_zero _ _
    · rw [BQ.eval_subK, BQ.eval_subst, eu, ev, hk₁def, if_neg h1]; simp [ℓ₁]
    · rcases hshape with h | ⟨hl1, hl2, h1⟩
      · exact absurd h h2
      rw [BQ.eval_sumSq ((hl1.subst _ _ _).subK _) ((hl2.subst _ _ _).subK _), BQ.eval_subK,
        BQ.eval_subK, BQ.eval_subst, BQ.eval_subst, eu, ev, hk₁def, hk₂def,
        if_neg (by omega), if_neg h2]
      simp [ℓ₁, ℓ₂]

/-- The value `c k₁^{e₁} k₂^{e₂}` of the first denominator. -/
def val₁ (D : D6Data) (k₁ k₂ : ℤ) : ℚ := D.c * (k₁ : ℚ) ^ D.e₁ * (k₂ : ℚ) ^ D.e₂
/-- The value `c' k₁^{e₁'} k₂^{e₂'}` of the second denominator. -/
def val₂ (D : D6Data) (k₁ k₂ : ℤ) : ℚ := D.c' * (k₁ : ℚ) ^ D.e₁' * (k₂ : ℚ) ^ D.e₂'

/-- `Check` with every quantifier bounded by an explicit `Finset`: the integers `β, β'` are the
numerators of the two values (which must be integers), and the binary quadratic question is
asked of the predicate `BQPred`. -/
def CheckFin (w : IParam) (D : D6Data) : Prop :=
  ∃ k₁ ∈ Finset.Icc (-kBound w D) (kBound w D), ∃ k₂ ∈ Finset.Icc (-kBound w D) (kBound w D),
    k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ (D.val₁ k₁ k₂).den = 1 ∧ (D.val₂ k₁ k₂).den = 1 ∧
      D.val₁ k₁ k₂ ≠ 0 ∧ D.val₂ k₁ k₂ ≠ 0 ∧
      ∃ u0 ∈ Finset.Ico 0 |(D.val₁ k₁ k₂).num * (D.val₂ k₁ k₂).num|,
      ∃ v0 ∈ Finset.Ico 0 |(D.val₁ k₁ k₂).num * (D.val₂ k₁ k₂).num|,
        (D.val₁ k₁ k₂).num ∣ hev w.a w.m u0 v0 ∧ (D.val₂ k₁ k₂).num ∣ hev w.a' w.m' u0 v0 ∧
        BQPred (D.sys k₁ k₂ u0 v0 ((D.val₁ k₁ k₂).num * (D.val₂ k₁ k₂).num)).coeffs

lemma exists_int_eq_iff (r : ℚ) (P : ℤ → Prop) :
    (∃ β : ℤ, β ≠ 0 ∧ (β : ℚ) = r ∧ P β) ↔ r.den = 1 ∧ r ≠ 0 ∧ P r.num := by
  constructor
  · rintro ⟨β, hβ, rfl, hP⟩
    exact ⟨Rat.den_intCast β, by exact_mod_cast hβ, by rwa [Rat.num_intCast]⟩
  · rintro ⟨h1, h0, hP⟩
    refine ⟨r.num, ?_, Rat.coe_int_num_of_den_eq_one h1, hP⟩
    intro h; apply h0; rw [← Rat.coe_int_num_of_den_eq_one h1, h, Int.cast_zero]

lemma check_iff (w : IParam) (D : D6Data) : D.Check w ↔ D.CheckFin w := by
  unfold Check CheckFin
  refine exists_congr fun k₁ => and_congr_right fun _ => exists_congr fun k₂ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨β, β', hβ, hβ', eβ, eβ', rest⟩
    have h1 := (exists_int_eq_iff (D.val₁ k₁ k₂) fun _ => True).1 ⟨β, hβ, eβ, trivial⟩
    have h2 := (exists_int_eq_iff (D.val₂ k₁ k₂) fun _ => True).1 ⟨β', hβ', eβ', trivial⟩
    have n1 : (D.val₁ k₁ k₂).num = β := by
      rw [show D.val₁ k₁ k₂ = (β : ℚ) from eβ.symm, Rat.num_intCast]
    have n2 : (D.val₂ k₁ k₂).num = β' := by
      rw [show D.val₂ k₁ k₂ = (β' : ℚ) from eβ'.symm, Rat.num_intCast]
    refine ⟨h1.1, h2.1, h1.2.1, h2.2.1, ?_⟩
    rw [n1, n2]
    obtain ⟨u0, hu0, v0, hv0, hd, hd', hs⟩ := rest
    exact ⟨u0, hu0, v0, hv0, hd, hd', (BQ.solvable_iff _).1 hs⟩
  · rintro ⟨h1, h2, h01, h02, u0, hu0, v0, hv0, hd, hd', hs⟩
    refine ⟨_, _, ?_, ?_, (Rat.coe_int_num_of_den_eq_one h1).trans rfl,
      (Rat.coe_int_num_of_den_eq_one h2).trans rfl, u0, hu0, v0, hv0, hd, hd',
      (BQ.solvable_iff _).2 hs⟩
    · intro h; apply h01; rw [← Rat.coe_int_num_of_den_eq_one h1, h, Int.cast_zero]
    · intro h; apply h02; rw [← Rat.coe_int_num_of_den_eq_one h2, h, Int.cast_zero]

end D6Data

/-! ### Deciding the binary quadratic question of D6 -/

namespace BQ

/-- `q = A x² + B xy + C y²` (no linear part) with `B² − 4AC` not a square: an irreducible
quadratic form. -/
def IsNonsplit (q : BQ) : Prop :=
  q.D = 0 ∧ q.E = 0 ∧ q.F = 0 ∧ ∀ r : ℤ, r * r ≠ q.B ^ 2 - 4 * q.A * q.C

end BQ

namespace D6Data

/-- The shapes of Lemma 2.7: one pole form in use is linear or an irreducible quadratic form; two
pole forms in use are linear. -/
def Shape (D : D6Data) : Prop :=
  (D.e₂ + D.e₂' = 0 → D.L₁.IsLinear ∨ D.L₁.IsNonsplit) ∧
    (D.e₂ + D.e₂' ≠ 0 → D.L₁.IsLinear ∧ D.L₂.IsLinear)

end D6Data

/-- `a x + b y = r` is solvable in `ℤ²` iff `gcd(a, b) ∣ r`. -/
def lin1 (a b r : ℤ) : Bool := decide ((Int.gcd a b : ℤ) ∣ r)

lemma lin1_iff {a b r : ℤ} : lin1 a b r = true ↔ ∃ x y : ℤ, a * x + b * y = r := by
  simp only [lin1, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Int.gcdA a b * t, Int.gcdB a b * t, ?_⟩
    rw [ht, Int.gcd_eq_gcd_ab]; ring
  · rintro ⟨x, y, rfl⟩
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) x)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) y)

/-- Solvability in `ℤ²` of `a₁x + b₁y = r₁, a₂x + b₂y = r₂`. -/
def lin2 (a1 b1 r1 a2 b2 r2 : ℤ) : Bool :=
  if a1 * b2 - a2 * b1 ≠ 0 then
    decide (a1 * b2 - a2 * b1 ∣ r1 * b2 - r2 * b1) && decide (a1 * b2 - a2 * b1 ∣ a1 * r2 - a2 * r1)
  else if a1 ≠ 0 ∨ b1 ≠ 0 then
    decide (a2 * r1 = a1 * r2) && decide (b2 * r1 = b1 * r2) && lin1 a1 b1 r1
  else if a2 ≠ 0 ∨ b2 ≠ 0 then decide (r1 = 0) && lin1 a2 b2 r2
  else decide (r1 = 0) && decide (r2 = 0)

lemma lin2_iff {a1 b1 r1 a2 b2 r2 : ℤ} :
    lin2 a1 b1 r1 a2 b2 r2 = true ↔ ∃ x y : ℤ, a1 * x + b1 * y = r1 ∧ a2 * x + b2 * y = r2 := by
  unfold lin2
  split_ifs with hd h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
      refine ⟨p, q, mul_left_cancel₀ hd ?_, mul_left_cancel₀ hd ?_⟩
      · linear_combination (-a1) * hp + (-b1) * hq
      · linear_combination (-a2) * hp + (-b2) * hq
    · rintro ⟨x, y, e1, e2⟩
      exact ⟨⟨x, by rw [← e1, ← e2]; ring⟩, ⟨y, by rw [← e1, ← e2]; ring⟩⟩
  · push Not at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, lin1_iff]
    constructor
    · rintro ⟨⟨hA, hB⟩, x, y, e1⟩
      refine ⟨x, y, e1, ?_⟩
      rcases h1 with h1 | h1
      · apply mul_left_cancel₀ h1
        linear_combination a2 * e1 + y * hd + hA
      · apply mul_left_cancel₀ h1
        linear_combination b2 * e1 - x * hd + hB
    · rintro ⟨x, y, e1, e2⟩
      refine ⟨⟨?_, ?_⟩, x, y, e1⟩
      · linear_combination -a2 * e1 + a1 * e2 - y * hd
      · linear_combination -b2 * e1 + b1 * e2 + x * hd
  · push Not at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, lin1_iff, h1.1, h1.2, zero_mul, add_zero]
    constructor
    · rintro ⟨rfl, x, y, e⟩; exact ⟨x, y, rfl, e⟩
    · rintro ⟨x, y, e1, e2⟩; exact ⟨e1.symm, x, y, e2⟩
  · push Not at h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, h1.1, h1.2, h2.1, h2.2, zero_mul, add_zero]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨0, 0, rfl, rfl⟩
    · rintro ⟨-, -, e1, e2⟩; exact ⟨e1.symm, e2.symm⟩

namespace D6Data

/-- **The decision of `sys`**: no pole form: yes; one linear pole form: a linear
Diophantine equation; one irreducible quadratic pole form: Theorem B's `Gauss.Dec`; two linear pole
forms: a linear system. -/
def sysDec (D : D6Data) (k₁ k₂ u0 v0 M : ℤ) : Bool :=
  if D.e₂ + D.e₂' = 0 then
    if D.e₁ + D.e₁' = 0 then true
    else if D.L₁.A = 0 ∧ D.L₁.B = 0 ∧ D.L₁.C = 0 then
      lin1 (D.L₁.D * M) (D.L₁.E * M) (k₁ - D.L₁.F - D.L₁.D * u0 - D.L₁.E * v0)
    else Gauss.Dec D.L₁.A D.L₁.B D.L₁.C k₁ M u0 v0
  else lin2 (D.L₁.D * M) (D.L₁.E * M) (k₁ - D.L₁.F - D.L₁.D * u0 - D.L₁.E * v0)
    (D.L₂.D * M) (D.L₂.E * M) (k₂ - D.L₂.F - D.L₂.D * u0 - D.L₂.E * v0)

lemma linear_eval {q : BQ} (h : q.IsLinear) (x y : ℤ) : q.eval x y = q.D * x + q.E * y + q.F := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [BQ.eval, h1, h2, h3]

theorem sysDec_iff (hG : Gauss.GaussCycle) {D : D6Data} (hS : D.Shape) {k₁ k₂ u0 v0 M : ℤ}
    (hk : k₁ ≠ 0) (hM : M ≠ 0) : D.sysDec k₁ k₂ u0 v0 M = true ↔ (D.sys k₁ k₂ u0 v0 M).Solvable := by
  unfold sysDec sys BQ.Solvable
  split_ifs with h2 h1 hlin
  · simp only [true_iff]; exact ⟨0, 0, BQ.eval_zero 0 0⟩
  · rw [lin1_iff]
    simp only [BQ.eval_subK, BQ.eval_subst, linear_eval hlin]
    constructor
    · rintro ⟨x, y, e⟩; exact ⟨x, y, by linear_combination e⟩
    · rintro ⟨x, y, e⟩; exact ⟨x, y, by linear_combination e⟩
  · obtain ⟨hD, hE, hF, hns⟩ := (hS.1 h2).resolve_left hlin
    rw [Gauss.dec_correct hG hns hk hM]
    simp only [BQ.eval_subK, BQ.eval_subst]
    simp only [BQ.eval, hD, hE, hF]
    constructor
    · rintro ⟨u, v, e, hu, hv⟩
      obtain ⟨U, hU⟩ := (Int.modEq_iff_dvd.1 hu)
      obtain ⟨V, hV⟩ := (Int.modEq_iff_dvd.1 hv)
      refine ⟨-U, -V, ?_⟩
      have eu : u0 + M * -U = u := by linarith
      have ev : v0 + M * -V = v := by linarith
      rw [eu, ev]; linear_combination e
    · rintro ⟨U, V, e⟩
      refine ⟨u0 + M * U, v0 + M * V, by linear_combination e, ?_, ?_⟩
      · exact Int.modEq_iff_dvd.2 ⟨-U, by ring⟩
      · exact Int.modEq_iff_dvd.2 ⟨-V, by ring⟩
  · obtain ⟨hl1, hl2⟩ := hS.2 h2
    rw [lin2_iff]
    simp only [BQ.eval_sumSq ((hl1.subst _ _ _).subK _) ((hl2.subst _ _ _).subK _), BQ.eval_subK,
      BQ.eval_subst, linear_eval hl1, linear_eval hl2]
    constructor
    · rintro ⟨x, y, e1, e2⟩
      exact ⟨x, y, by rw [show (D.L₁.D * (u0 + M * x) + D.L₁.E * (v0 + M * y) + D.L₁.F - k₁) = 0 by
        linear_combination e1, show (D.L₂.D * (u0 + M * x) + D.L₂.E * (v0 + M * y) + D.L₂.F - k₂) = 0
        by linear_combination e2]; ring⟩
    · rintro ⟨x, y, e⟩
      have s1 := sq_nonneg (D.L₁.D * (u0 + M * x) + D.L₁.E * (v0 + M * y) + D.L₁.F - k₁)
      have s2 := sq_nonneg (D.L₂.D * (u0 + M * x) + D.L₂.E * (v0 + M * y) + D.L₂.F - k₂)
      have z1 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith :
        (D.L₁.D * (u0 + M * x) + D.L₁.E * (v0 + M * y) + D.L₁.F - k₁) ^ 2 = 0)
      have z2 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith :
        (D.L₂.D * (u0 + M * x) + D.L₂.E * (v0 + M * y) + D.L₂.F - k₂) ^ 2 = 0)
      exact ⟨x, y, by linear_combination z1, by linear_combination z2⟩

/-- `CheckFin` with the binary quadratic question decided by `sysDec`. -/
def CheckDec (w : IParam) (D : D6Data) : Prop :=
  ∃ k₁ ∈ Finset.Icc (-kBound w D) (kBound w D), ∃ k₂ ∈ Finset.Icc (-kBound w D) (kBound w D),
    k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ (D.val₁ k₁ k₂).den = 1 ∧ (D.val₂ k₁ k₂).den = 1 ∧
      D.val₁ k₁ k₂ ≠ 0 ∧ D.val₂ k₁ k₂ ≠ 0 ∧
      ∃ u0 ∈ Finset.Ico 0 |(D.val₁ k₁ k₂).num * (D.val₂ k₁ k₂).num|,
      ∃ v0 ∈ Finset.Ico 0 |(D.val₁ k₁ k₂).num * (D.val₂ k₁ k₂).num|,
        (D.val₁ k₁ k₂).num ∣ hev w.a w.m u0 v0 ∧ (D.val₂ k₁ k₂).num ∣ hev w.a' w.m' u0 v0 ∧
        D.sysDec k₁ k₂ u0 v0 ((D.val₁ k₁ k₂).num * (D.val₂ k₁ k₂).num) = true

instance (w : IParam) (D : D6Data) : Decidable (D.CheckDec w) := by
  unfold CheckDec; infer_instance

lemma checkFin_iff_dec (hG : Gauss.GaussCycle) (w : IParam) {D : D6Data} (hS : D.Shape) :
    D.CheckFin w ↔ D.CheckDec w := by
  unfold CheckFin CheckDec
  refine exists_congr fun k₁ => and_congr_right fun _ => exists_congr fun k₂ =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hk1, hk2, hd1, hd2, hv1, hv2, u0, hu0, v0, hv0, a, b, hq⟩
    refine ⟨hk1, hk2, hd1, hd2, hv1, hv2, u0, hu0, v0, hv0, a, b, ?_⟩
    rw [sysDec_iff hG hS hk1 (mul_ne_zero (Rat.num_ne_zero.2 hv1) (Rat.num_ne_zero.2 hv2))]
    exact (BQ.solvable_iff _).2 hq
  · rintro ⟨hk1, hk2, hd1, hd2, hv1, hv2, u0, hu0, v0, hv0, a, b, hq⟩
    refine ⟨hk1, hk2, hd1, hd2, hv1, hv2, u0, hu0, v0, hv0, a, b, ?_⟩
    rw [sysDec_iff hG hS hk1 (mul_ne_zero (Rat.num_ne_zero.2 hv1) (Rat.num_ne_zero.2 hv2))] at hq
    exact (BQ.solvable_iff _).1 hq

end D6Data

end Smale5
