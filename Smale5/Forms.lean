/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Defs

/-!
# Binary forms attached to polynomials, and Lemma 2.6 (integrality of values)

`hev p m u v = ∑_{i ≤ m} pᵢ uⁱ v^{m-i}`. For `a/b` in lowest terms of degree `m` and coprime integers
`(u, v)` with `B(u,v) ≠ 0` and `B(u,v) ∣ A(u,v)`, `|B(u,v)| ≤ R` with the explicit
`R = |Res_{m,m}(a, b) · Res_{m,m}(ā, b̄)| + |b₀|`, `ā, b̄` the reflections (Lemma 2.6(ii)).
-/

noncomputable section

open Polynomial

namespace Smale5

section hev

variable {R : Type*} [CommRing R]

@[simp] lemma hev_add (p q : R[X]) (m : ℕ) (u v : R) :
    hev (p + q) m u v = hev p m u v + hev q m u v := by
  simp [hev]

@[simp] lemma hev_zero (m : ℕ) (u v : R) : hev (0 : R[X]) m u v = 0 := by simp [hev]

lemma hev_mul (p q : R[X]) {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) (u v : R) :
    hev (p * q) (m + n) u v = hev p m u v * hev q n u v := by
  simp [hev, homogenize_mul p q hp hq]

@[simp] lemma hev_C (c : R) (m : ℕ) (u v : R) : hev (C c) m u v = c * v ^ m := by
  simp [hev]

@[simp] lemma hev_C_mul (c : R) (p : R[X]) (m : ℕ) (u v : R) :
    hev (C c * p) m u v = c * hev p m u v := by
  simp [hev]

lemma hev_monomial (n m : ℕ) (r : R) (u v : R) :
    hev (monomial n r) m u v = if n ≤ m then r * u ^ n * v ^ (m - n) else 0 := by
  split_ifs with h
  · simp only [hev, homogenize_monomial h, MvPolynomial.eval_monomial]
    simp [Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]
  · simp [hev, homogenize_monomial_of_lt (not_le.mp h)]

lemma hev_zero_deg (p : R[X]) (u v : R) : hev p 0 u v = p.coeff 0 := by
  conv_lhs => rw [p.as_sum_range' (p.natDegree + 1) (Nat.lt_succ_self _)]
  simp only [hev, homogenize_finsetSum, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [homogenize_monomial_of_lt (Nat.pos_of_ne_zero hi)]
    simp
  · simp

lemma hev_pow (p : R[X]) {m : ℕ} (hp : p.natDegree ≤ m) (k : ℕ) (u v : R) :
    hev (p ^ k) (m * k) u v = hev p m u v ^ k := by
  induction k with
  | zero => rw [pow_zero, Nat.mul_zero, pow_zero, hev_zero_deg, coeff_one_zero]
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ, hev_mul _ _ (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)) hp,
      ih, pow_succ]

lemma hev_map {S : Type*} [CommRing S] (φ : R →+* S) (p : R[X]) (m : ℕ) (u v : R) :
    hev (p.map φ) m (φ u) (φ v) = φ (hev p m u v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, hp, hq]
  | monomial n r =>
    rw [Polynomial.map_monomial, hev_monomial, hev_monomial]
    split_ifs <;> simp

/-- The value at `(u, v)` with `v = 1`. -/
lemma hev_one {K : Type*} [Field K] (p : K[X]) {m : ℕ} (hp : p.natDegree ≤ m) (u : K) :
    hev p m u 1 = p.eval u := by
  rw [hev, eval_homogenize hp _ (by simp)]
  simp

/-- The reflection `T^m p(1/T)` swaps the two variables of the form. -/
lemma hev_reflect (p : R[X]) (m : ℕ) (u v : R) : hev (reflect m p) m u v = hev p m v u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [reflect_add, hp, hq]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, reflect_C_mul_X_pow, C_mul_X_pow_eq_monomial,
      C_mul_X_pow_eq_monomial, hev_monomial, hev_monomial]
    by_cases h : n ≤ m
    · rw [revAt_le h, if_pos (Nat.sub_le m n), if_pos h, Nat.sub_sub_self h]
      ring
    · have h' : revAt m n = n := by
        exact revAt_eq_self_of_lt (by omega)
      rw [h', if_neg h, if_neg h]

/-- Values of integer forms are compatible with reduction modulo `M`. -/
lemma hev_modEq (p : ℤ[X]) (m : ℕ) {u v u' v' M : ℤ} (hu : u ≡ u' [ZMOD M])
    (hv : v ≡ v' [ZMOD M]) : hev p m u v ≡ hev p m u' v' [ZMOD M] := by
  set φ := Ideal.Quotient.mk (Ideal.span {M})
  have key : ∀ x y : ℤ, x ≡ y [ZMOD M] ↔ φ x = φ y := by
    intro x y
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Int.modEq_iff_dvd, dvd_sub_comm]
  rw [key] at hu hv ⊢
  rw [← hev_map, ← hev_map, hu, hv]

end hev

section resultant

/-- Over a field: `a, b` coprime, of degree `≤ m`, one of degree `m` ⇒ `Res_{m,m}(a, b) ≠ 0`. -/
lemma resultant_ne_zero_of_lowest {K : Type*} [Field K] {a b : K[X]} {m : ℕ}
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) (hm : a.coeff m ≠ 0 ∨ b.coeff m ≠ 0)
    (hc : IsCoprime a b) : resultant a b m m ≠ 0 := by
  have key : ∀ {a b : K[X]}, a.natDegree ≤ m → b.natDegree ≤ m → a.coeff m ≠ 0 →
      IsCoprime a b → resultant a b m m ≠ 0 := by
    intro a b ha hb ham hc
    have hda : a.natDegree = m := le_antisymm ha (le_natDegree_of_ne_zero ham)
    subst hda
    obtain ⟨k, hk⟩ : ∃ k, a.natDegree = b.natDegree + k := ⟨a.natDegree - b.natDegree, by omega⟩
    have e1 : resultant a b a.natDegree a.natDegree =
        resultant a b a.natDegree (b.natDegree + k) := by rw [← hk]
    rw [e1, resultant_add_right_deg (f := a) (g := b) (m := a.natDegree) (n := b.natDegree) k le_rfl]
    exact mul_ne_zero (pow_ne_zero _ ham) (resultant_ne_zero a b hc)
  rcases hm with hm | hm
  · exact key ha hb hm hc
  · rw [resultant_comm]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (key hb ha hm hc.symm)

/-- Reflection preserves coprimality of a pair of exact degree `m`. -/
lemma isCoprime_reflect {K : Type*} [Field K] {a b : K[X]} {m : ℕ}
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) (hm : a.coeff m ≠ 0 ∨ b.coeff m ≠ 0)
    (hc : IsCoprime a b) : IsCoprime (reflect m a) (reflect m b) := by
  obtain ⟨s, t, hst⟩ := hc
  set N := max s.natDegree t.natDegree
  have e : reflect N s * reflect m a + reflect N t * reflect m b = X ^ (N + m) := by
    rw [← reflect_mul _ _ (le_max_left _ _) ha, ← reflect_mul _ _ (le_max_right _ _) hb,
      ← reflect_add, hst, reflect_one]
  have hcop : ∀ {x y s' t' : K[X]}, x.coeff 0 ≠ 0 → s' * x + t' * y = X ^ (N + m) →
      IsCoprime x y := by
    intro x y s' t' hx hxy
    have h1 : IsCoprime x X := by
      rw [isCoprime_comm]
      exact (irreducible_X.coprime_iff_not_dvd).2 (by rwa [X_dvd_iff])
    have h2 : IsCoprime x (y * t' + x * s') := by
      rw [show y * t' + x * s' = X ^ (N + m) by rw [← hxy]; ring]
      exact h1.pow_right
    exact (IsCoprime.add_mul_left_right_iff.1 h2).of_mul_right_left
  rcases hm with hm | hm
  · exact hcop (by rwa [coeff_reflect, revAt_le (Nat.zero_le m), Nat.sub_zero]) e
  · exact (hcop (x := reflect m b) (y := reflect m a) (s' := reflect N t) (t' := reflect N s)
      (by rwa [coeff_reflect, revAt_le (Nat.zero_le m), Nat.sub_zero]) (by rw [← e]; ring)).symm

/-- The explicit bound of Lemma 2.6(ii). -/
def resBound (a b : ℤ[X]) (m : ℕ) : ℕ :=
  (resultant a b m m * resultant (reflect m a) (reflect m b) m m).natAbs + (b.coeff 0).natAbs

lemma LowestTerms.resultant_ne_zero {a b : ℤ[X]} {m : ℕ} (h : LowestTerms a b m) :
    resultant a b m m * resultant (reflect m a) (reflect m b) m m ≠ 0 := by
  obtain ⟨ha, hb, hm, -, hc⟩ := h
  set φ := Int.castRingHom ℚ
  have hinj : Function.Injective φ := RingHom.injective_int φ
  have ha' : (a.map φ).natDegree ≤ m := (natDegree_map_le).trans ha
  have hb' : (b.map φ).natDegree ≤ m := (natDegree_map_le).trans hb
  have hm' : (a.map φ).coeff m ≠ 0 ∨ (b.map φ).coeff m ≠ 0 := by
    simp only [coeff_map, ne_eq, map_eq_zero_iff φ hinj]; exact hm
  have h1 := resultant_ne_zero_of_lowest ha' hb' hm' hc
  have h0 : (a.map φ).coeff 0 ≠ 0 ∨ (b.map φ).coeff 0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hXa : (X : ℚ[X]) ∣ a.map φ := X_dvd_iff.2 hcon.1
    have hXb : (X : ℚ[X]) ∣ b.map φ := X_dvd_iff.2 hcon.2
    exact not_isUnit_X (hc.isUnit_of_dvd' hXa hXb)
  have hra : (reflect m (a.map φ)).natDegree ≤ m := natDegree_reflect_le.trans (max_le le_rfl ha')
  have hrb : (reflect m (b.map φ)).natDegree ≤ m := natDegree_reflect_le.trans (max_le le_rfl hb')
  have hrm : (reflect m (a.map φ)).coeff m ≠ 0 ∨ (reflect m (b.map φ)).coeff m ≠ 0 := by
    simp only [coeff_reflect, revAt_le (le_refl m), Nat.sub_self]; exact h0
  have h2 := resultant_ne_zero_of_lowest hra hrb hrm (isCoprime_reflect ha' hb' hm' hc)
  rw [reflect_map, reflect_map, resultant_map_map] at h2
  rw [resultant_map_map] at h1
  exact mul_ne_zero (fun h => h1 (by rw [h, map_zero])) (fun h => h2 (by rw [h, map_zero]))

/-- **Lemma 2.6(ii).** For `a/b` in lowest terms of degree `m` and coprime `(u, v)` with
`B(u,v) ≠ 0` dividing `A(u,v)`: `|B(u,v)| ≤ resBound a b m`. -/
lemma natAbs_hev_le_resBound {a b : ℤ[X]} {m : ℕ} (h : LowestTerms a b m) {u v : ℤ}
    (huv : IsCoprime u v) (hdvd : hev b m u v ∣ hev a m u v) :
    (hev b m u v).natAbs ≤ resBound a b m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hev_zero_deg]; unfold resBound; omega
  have hne := h.resultant_ne_zero
  obtain ⟨ha, hb, -, -, -⟩ := h
  have chart : ∀ (a b : ℤ[X]) (x y : ℤ), a.natDegree ≤ m → b.natDegree ≤ m →
      hev b m x y ∣ hev a m x y → hev b m x y ∣ resultant a b m m * y ^ (m + (m - 1)) := by
    intro a b x y ha hb hd
    obtain ⟨p, q, hp, hq, e⟩ := exists_mul_add_mul_eq_C_resultant a b ha hb (Or.inl hm.ne')
    have hp' : p.natDegree ≤ m - 1 := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · have := (natDegree_lt_iff_degree_lt hp0).2 hp; omega
    have hq' : q.natDegree ≤ m - 1 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have := (natDegree_lt_iff_degree_lt hq0).2 hq; omega
    have key := congrArg (fun r => hev r (m + (m - 1)) x y) e
    simp only [hev_add, hev_mul _ _ ha hp', hev_mul _ _ hb hq', hev_C] at key
    rw [← key]
    exact dvd_add (Dvd.dvd.mul_right hd _) (dvd_mul_right _ _)
  have h1 := chart a b u v ha hb hdvd
  have hra : (reflect m a).natDegree ≤ m := natDegree_reflect_le.trans (max_le le_rfl ha)
  have hrb : (reflect m b).natDegree ≤ m := natDegree_reflect_le.trans (max_le le_rfl hb)
  have h2 := chart (reflect m a) (reflect m b) v u hra hrb (by rwa [hev_reflect, hev_reflect])
  rw [hev_reflect] at h2
  set r := resultant a b m m
  set r' := resultant (reflect m a) (reflect m b) m m
  obtain ⟨x, y, hxy⟩ := huv.pow (m := m + (m - 1)) (n := m + (m - 1))
  have e : r * r' = x * r * (r' * u ^ (m + (m - 1))) + y * r' * (r * v ^ (m + (m - 1))) := by
    linear_combination (-(r * r')) * hxy
  have hd : hev b m u v ∣ r * r' := by
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left h2 _) (Dvd.dvd.mul_left h1 _)
  exact (Int.natAbs_le_of_dvd_ne_zero hd hne).trans (Nat.le_add_right _ _)

end resultant

end Smale5
