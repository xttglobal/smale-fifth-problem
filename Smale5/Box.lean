/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Defs

/-!
# Steps D2–D4: the box

`boxRad g = (3 max(1, ht g))^{δ^{2^420}}`, `δ = totalDegree g`. Every integer zero of `g` is
matched by one in the box `[-boxRad g, boxRad g]²` when
* `g` does not involve `y` (or `x`) (univariate factor, step D2);
* `g` has total degree `≤ 1` (the line case of step D5);
* (H1) applies: `g` absolutely irreducible with `2 g_C + n_C > 2` (step D4, `siegel_box`).
-/

noncomputable section

open Polynomial

namespace Smale5

/-- The radius of the search box of step D4. -/
def boxRad (g : MvPolynomial (Fin 2) ℤ) : ℕ := (3 * max 1 (ht g)) ^ (g.totalDegree ^ 2 ^ 420)

/-- `g` has a zero in the box of step D4. -/
def BoxZero (g : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ a ∈ Finset.Icc (-(boxRad g : ℤ)) (boxRad g), ∃ b ∈ Finset.Icc (-(boxRad g : ℤ)) (boxRad g),
    MvPolynomial.eval ![a, b] g = 0

lemma coeff_natAbs_le_ht (g : MvPolynomial (Fin 2) ℤ) (s : Fin 2 →₀ ℕ) :
    (g.coeff s).natAbs ≤ ht g := by
  by_cases hs : s ∈ g.support
  · exact Finset.le_sup (f := fun s => (g.coeff s).natAbs) hs
  · rw [MvPolynomial.notMem_support_iff.1 hs]; simp

lemma ht_le_boxRad {g : MvPolynomial (Fin 2) ℤ} (hg : 1 ≤ g.totalDegree) :
    3 * max 1 (ht g) ≤ boxRad g := by
  unfold boxRad
  have h1 : 1 ≤ g.totalDegree ^ 2 ^ 420 := Nat.one_le_pow _ _ hg
  calc 3 * max 1 (ht g) = (3 * max 1 (ht g)) ^ 1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) h1

lemma totalDegree_pos_of_zero {g : MvPolynomial (Fin 2) ℤ} (hg : g ≠ 0) {a b : ℤ}
    (h : MvPolynomial.eval ![a, b] g = 0) : 1 ≤ g.totalDegree := by
  by_contra h0
  push Not at h0
  have := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := g)).1 (by omega)
  rw [this, MvPolynomial.eval_C] at h
  apply hg
  rw [this, h, map_zero]

lemma mem_box {g : MvPolynomial (Fin 2) ℤ} {a : ℤ} (h : |a| ≤ boxRad g) :
    a ∈ Finset.Icc (-(boxRad g : ℤ)) (boxRad g) :=
  Finset.mem_Icc.2 (abs_le.1 h)

/-! ### Integer roots -/

/-- An integer root of a nonzero integer polynomial is at most its largest coefficient. -/
lemma natAbs_root_le (r : ℤ[X]) (hr : r ≠ 0) {a : ℤ} (ha : r.eval a = 0) :
    a.natAbs ≤ (r.coeff r.natTrailingDegree).natAbs := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  set k := r.natTrailingDegree
  obtain ⟨q, hq⟩ : X ^ k ∣ r := X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have hq0 : q.coeff 0 = r.coeff k := by
    rw [hq, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  have hqa : q.eval a = 0 := by
    rw [hq, eval_mul, eval_pow, eval_X] at ha
    exact (mul_eq_zero.1 ha).resolve_left (pow_ne_zero _ ha0)
  have hdvd : a ∣ q.coeff 0 := by
    have := sub_dvd_eval_sub a 0 q
    rw [hqa, sub_zero, zero_sub, dvd_neg, ← coeff_zero_eq_eval_zero] at this
    exact this
  rw [hq0] at hdvd
  exact Int.natAbs_le_of_dvd_ne_zero hdvd (show r.trailingCoeff ≠ 0 from mt trailingCoeff_eq_zero.1 hr)

lemma fin2_eq : ∀ {i j k : Fin 2}, i ≠ j → k ≠ i → k = j := by decide

/-- If no monomial of `g` contains `X j`, then an integer zero `(a, b)` of `g ≠ 0` has its other
coordinate bounded by `ht g`. -/
lemma natAbs_le_ht_of_degreeOf_eq_zero {g : MvPolynomial (Fin 2) ℤ} (hg : g ≠ 0) {i j : Fin 2}
    (hij : i ≠ j) (hj : ∀ s ∈ g.support, s j = 0) (x : Fin 2 → ℤ)
    (hx : MvPolynomial.eval x g = 0) : (x i).natAbs ≤ ht g := by
  classical
  set r : ℤ[X] := ∑ s ∈ g.support, C (g.coeff s) * X ^ s i
  have hprod : ∀ s ∈ g.support, ∏ k, x k ^ s k = x i ^ s i := by
    intro s hs
    rw [Fintype.prod_eq_single i]
    intro k hk
    rw [fin2_eq hij hk, hj s hs, pow_zero]
  have hr : r.eval (x i) = 0 := by
    rw [← hx, MvPolynomial.eval_eq']
    simp only [r, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun s hs => by rw [hprod s hs]
  have huniq : ∀ s ∈ g.support, ∀ t ∈ g.support, s i = t i → s = t := by
    intro s hs t ht hst
    ext k
    by_cases hk : k = i
    · rw [hk, hst]
    · rw [fin2_eq hij hk, hj s hs, hj t ht]
  have hcoeff : ∀ n, r.coeff n = ∑ s ∈ g.support.filter (fun s => s i = n), g.coeff s := by
    intro n
    simp only [r, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => if_congr eq_comm rfl rfl
  have hbound : ∀ n, (r.coeff n).natAbs ≤ ht g := by
    intro n
    rw [hcoeff]
    rcases Finset.eq_empty_or_nonempty (g.support.filter fun s => s i = n) with he | ⟨s, hs⟩
    · rw [he]; simp
    · have : g.support.filter (fun s => s i = n) = {s} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_singleton] at hs ⊢
        constructor
        · rintro ⟨ht, htn⟩; exact huniq t ht s hs.1 (htn.trans hs.2.symm)
        · rintro rfl; exact hs
      rw [this, Finset.sum_singleton]
      exact coeff_natAbs_le_ht g s
  have hr0 : r ≠ 0 := by
    obtain ⟨s, hs⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hg)
    intro h0
    have := hcoeff (s i)
    rw [h0, coeff_zero] at this
    have hfil : g.support.filter (fun t => t i = s i) = {s} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨ht, hts⟩ => huniq t ht s hs hts, by rintro rfl; exact ⟨hs, rfl⟩⟩
    rw [hfil, Finset.sum_singleton] at this
    exact (MvPolynomial.mem_support_iff.1 hs) this.symm
  exact (natAbs_root_le r hr0 hr).trans (hbound _)

lemma eval_indep {g : MvPolynomial (Fin 2) ℤ} {j : Fin 2} (hj : ∀ s ∈ g.support, s j = 0)
    (x y : Fin 2 → ℤ) (hxy : ∀ k, k ≠ j → x k = y k) :
    MvPolynomial.eval x g = MvPolynomial.eval y g := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun s hs => ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k = j
  · rw [hk, hj s hs]; simp
  · rw [hxy k hk]

/-- **Step D2.** A factor in which `y` (resp. `x`) does not occur has a zero in the box if it has
one at all. -/
lemma boxZero_of_degreeOf_eq_zero {g : MvPolynomial (Fin 2) ℤ} (hg : g ≠ 0) {j : Fin 2}
    (hj : g.degreeOf j = 0) {a b : ℤ} (hab : MvPolynomial.eval ![a, b] g = 0) : BoxZero g := by
  have hs : ∀ s ∈ g.support, s j = 0 := fun s hs =>
    Nat.eq_zero_of_le_zero (hj ▸ MvPolynomial.monomial_le_degreeOf j hs)
  have hδ := ht_le_boxRad (totalDegree_pos_of_zero hg hab)
  fin_cases j
  · -- `x` does not occur: use `(0, b)`
    have h0 : MvPolynomial.eval ![0, b] g = 0 := by
      rw [← hab]; exact eval_indep hs _ _ fun k hk => by fin_cases k <;> simp at hk ⊢
    have hb := natAbs_le_ht_of_degreeOf_eq_zero hg (i := 1) (j := 0) (by decide) hs _ h0
    refine ⟨0, mem_box (by simp), b, mem_box ?_, h0⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hb
    rw [Int.abs_eq_natAbs]; exact_mod_cast (hb.trans (le_max_right 1 _)).trans (by omega)
  · have h0 : MvPolynomial.eval ![a, 0] g = 0 := by
      rw [← hab]; exact eval_indep hs _ _ fun k hk => by fin_cases k <;> simp at hk ⊢
    have ha := natAbs_le_ht_of_degreeOf_eq_zero hg (i := 0) (j := 1) (by decide) hs _ h0
    refine ⟨a, mem_box ?_, 0, mem_box (by simp), h0⟩
    simp only [Matrix.cons_val_zero] at ha
    rw [Int.abs_eq_natAbs]; exact_mod_cast (ha.trans (le_max_right 1 _)).trans (by omega)

end Smale5
