/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Box

/-!
# Lines (step D5, `δ = 1`) and the use of (H1) (step D4)
-/

noncomputable section

open Polynomial EffectiveMordellSharp EffectiveMordellSharp.Arithmetic.PlaneModel
  EffectiveMordellSharp.Arithmetic.IntegralPoints

namespace Smale5

/-! ### Lines -/

lemma support_of_totalDegree_le_one {g : MvPolynomial (Fin 2) ℤ} (hg : g.totalDegree ≤ 1)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ g.support) :
    s = 0 ∨ s = Finsupp.single 0 1 ∨ s = Finsupp.single 1 1 := by
  have h := (MvPolynomial.le_totalDegree hs).trans hg
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  have : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) := by omega
  rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext k; fin_cases k <;> simp [h0, h1]
  · right; left; ext k; fin_cases k <;> simp [h0, h1]
  · right; right; ext k; fin_cases k <;> simp [h0, h1]

lemma eval_of_totalDegree_le_one {g : MvPolynomial (Fin 2) ℤ} (hg : g.totalDegree ≤ 1)
    (x : Fin 2 → ℤ) :
    MvPolynomial.eval x g = g.coeff 0 + g.coeff (Finsupp.single 0 1) * x 0 +
      g.coeff (Finsupp.single 1 1) * x 1 := by
  classical
  have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; have := congrArg (fun s : Fin 2 →₀ ℕ => s 0) h; simp at this
  have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; have := congrArg (fun s : Fin 2 →₀ ℕ => s 1) h; simp at this
  have h12 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
    intro h; have := congrArg (fun s : Fin 2 →₀ ℕ => s 0) h; simp at this
  rw [MvPolynomial.eval_eq', Finset.sum_subset (s₂ := {0, Finsupp.single 0 1, Finsupp.single 1 1})]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp [Finsupp.single_apply]
    ring
  · intro s hs
    rcases support_of_totalDegree_le_one hg hs with h | h | h <;> simp [h]
  · intro s _ hs
    rw [MvPolynomial.notMem_support_iff.1 hs, zero_mul]

/-- **Step D5 for `δ = 1`.** A line with an integer point has one in the box. -/
lemma boxZero_of_totalDegree_le_one {g : MvPolynomial (Fin 2) ℤ} (hg0 : g ≠ 0)
    (hg : g.totalDegree ≤ 1) {a b : ℤ} (hab : MvPolynomial.eval ![a, b] g = 0) : BoxZero g := by
  have hR : (ht g : ℤ) ≤ boxRad g := by
    have := ht_le_boxRad (totalDegree_pos_of_zero hg0 hab)
    have : ht g ≤ boxRad g := le_trans (by omega) this
    exact_mod_cast this
  have hev := eval_of_totalDegree_le_one hg
  set c := g.coeff 0
  set α := g.coeff (Finsupp.single 0 1)
  set β := g.coeff (Finsupp.single 1 1)
  have hc : |c| ≤ ht g := by rw [Int.abs_eq_natAbs]; exact_mod_cast coeff_natAbs_le_ht g _
  have hα : |α| ≤ ht g := by rw [Int.abs_eq_natAbs]; exact_mod_cast coeff_natAbs_le_ht g _
  have hβ : |β| ≤ ht g := by rw [Int.abs_eq_natAbs]; exact_mod_cast coeff_natAbs_le_ht g _
  have h0 : c + α * a + β * b = 0 := by rw [← hab, hev]; simp
  have mk : ∀ x y : ℤ, c + α * x + β * y = 0 → |x| ≤ ht g → |y| ≤ ht g → BoxZero g := by
    intro x y hxy hx hy
    refine ⟨x, mem_box (hx.trans hR), y, mem_box (hy.trans hR), ?_⟩
    rw [hev]; simpa using hxy
  have bound1 : ∀ {γ x : ℤ}, γ ≠ 0 → γ * x = -c → |x| ≤ ht g := by
    intro γ x hγ hx
    have h1 : 1 ≤ |γ| := Int.one_le_abs hγ
    have : |γ| * |x| = |c| := by rw [← abs_mul, hx, abs_neg]
    nlinarith [abs_nonneg x]
  by_cases hα0 : α = 0
  · by_cases hβ0 : β = 0
    · exact mk 0 0 (by rw [hα0, hβ0] at h0; simpa using h0) (by simp) (by simp)
    · exact mk 0 b (by rw [hα0] at h0; simpa using h0) (by simp)
        (bound1 hβ0 (by rw [hα0] at h0; linarith))
  · by_cases hβ0 : β = 0
    · exact mk a 0 (by rw [hβ0] at h0; simpa using h0) (bound1 hα0 (by rw [hβ0] at h0; linarith))
        (by simp)
    · -- both nonzero: move `a` into `[0, |β/d|)` along the line
      set d : ℤ := (Int.gcd α β : ℤ)
      have hd0 : d ≠ 0 := by
        simp only [d, ne_eq, Nat.cast_eq_zero, Int.gcd_eq_zero_iff]; tauto
      obtain ⟨p, hp⟩ : d ∣ α := Int.gcd_dvd_left α β
      obtain ⟨q, hq⟩ : d ∣ β := Int.gcd_dvd_right α β
      have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hβ0 hq
      have hline : c + α * (a % q) + β * (b + p * (a / q)) = 0 := by
        rw [Int.emod_def]; linear_combination h0 + (a / q) * p * hq - (a / q) * q * hp
      have ha'0 : 0 ≤ a % q := Int.emod_nonneg a hq0
      have ha'1 : a % q < |q| := by
        have := Int.emod_lt a hq0; rwa [Int.natCast_natAbs] at this
      generalize a % q = a' at hline ha'0 ha'1
      generalize b + p * (a / q) = b' at hline
      have hqβ : |q| ≤ |β| := by
        rw [hq, abs_mul]
        have : 1 ≤ |d| := Int.one_le_abs hd0
        nlinarith [abs_nonneg q]
      have hx : |a'| ≤ ht g := by rw [abs_of_nonneg ha'0]; linarith
      have hy : |b'| ≤ ht g := by
        have e : β * b' = -(c + α * a') := by linarith
        have h1 : |β| * |b'| ≤ |c| + |α| * a' := by
          rw [← abs_mul, e, abs_neg]
          calc |c + α * a'| ≤ |c| + |α * a'| := abs_add_le _ _
            _ = |c| + |α| * a' := by rw [abs_mul, abs_of_nonneg ha'0]
        have h2 : |α| * a' ≤ ht g * (|β| - 1) := by
          have : a' ≤ |β| - 1 := by linarith
          exact mul_le_mul hα this ha'0 (le_trans (abs_nonneg _) hα)
        have h3 : 1 ≤ |β| := Int.one_le_abs hβ0
        nlinarith [abs_nonneg b']
      exact mk a' b' hline hx hy

/-! ### (H1) -/

lemma absLogHeight_intCast (c : ℤ) :
    AbcStatement.absoluteLogHeight (c : ℚ) = Real.log ((max c.natAbs 1 : ℕ) : ℝ) := by
  rw [AbcStatement.absoluteLogHeight, Rat.logHeight₁_eq_log_max, Module.finrank_self]
  simp

lemma toQbar_eq (g : MvPolynomial (Fin 2) ℤ) :
    toQbar g = MvPolynomial.map (algebraMap ℚ Qbar) (toQ g) := by
  rw [toQbar, toQ, MvPolynomial.map_map]; congr 1

lemma totalDegree_toQ_le (g : MvPolynomial (Fin 2) ℤ) : (toQ g).totalDegree ≤ g.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset _ _)

lemma eval_toQ (g : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ) :
    MvPolynomial.eval (fun i => (x i : ℚ)) (toQ g) = (MvPolynomial.eval x g : ℚ) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [toQ]
  | add p q hp hq => simp only [toQ, map_add] at *; rw [hp, hq]; push_cast; ring
  | mul_X p i hp => simp only [toQ, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X] at *; rw [hp]; push_cast; ring

lemma eval_toQ_pair (g : MvPolynomial (Fin 2) ℤ) (a b : ℤ) :
    MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (toQ g) = (MvPolynomial.eval ![a, b] g : ℚ) := by
  have e : (![(a : ℚ), (b : ℚ)] : Fin 2 → ℚ) = fun i => ((![a, b] i : ℤ) : ℚ) := by
    funext i; fin_cases i <;> simp
  rw [e, eval_toQ]

lemma valuation_intCast_le_one (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (c : ℤ) : v.valuation ℚ (c : ℚ) ≤ 1 := by
  have := v.valuation_le_one (K := ℚ) (c : NumberField.RingOfIntegers ℚ)
  simpa using this

lemma fieldTerm_rat : AllDegrees.fieldTerm ℚ = 1 := by
  simp [AllDegrees.fieldTerm, Rat.numberField_discr, Module.finrank_self]

/-- **Step D4.** (H1) applied over `K = ℚ`, `S = ∅`: on an absolutely irreducible `g` with
`2 g_C + n_C > 2`, every integer point lies in the box. -/
theorem siegel_box (H1 : EffectiveMordellSharp.AllDegrees) (g : MvPolynomial (Fin 2) ℤ)
    {gen n : ℕ} (hT : Type' (toQbar g) gen n) (h2 : 2 < 2 * gen + n) {a b : ℤ}
    (hab : MvPolynomial.eval ![a, b] g = 0) : |a| ≤ boxRad g ∧ |b| ≤ boxRad g := by
  set Hr : ℝ := Real.log ((max (ht g) 1 : ℕ) : ℝ)
  have hH : ∀ m, AbcStatement.absoluteLogHeight ((toQ g).coeff m) ≤ Hr := by
    intro m
    rw [toQ, MvPolynomial.coeff_map, eq_intCast, absLogHeight_intCast]
    apply Real.log_le_log (by positivity)
    exact_mod_cast max_le_max (coeff_natAbs_le_ht g m) le_rfl
  have hP : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (toQ g) = 0 := by
    rw [eval_toQ_pair, hab, Int.cast_zero]
  have hint : ∀ v ∉ (∅ : Finset (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers ℚ))), ∀ j, v.valuation ℚ (![(a : ℚ), (b : ℚ)] j) ≤ 1 := by
    intro v _ j
    fin_cases j
    · simpa using valuation_intCast_le_one v a
    · simpa using valuation_intCast_le_one v b
  have key := H1.2 g.totalDegree gen n ℚ (algebraMap ℚ Qbar) (toQ g) Hr ∅
    (totalDegree_toQ_le g) (by rw [← toQbar_eq]; exact hT) h2 hH _ hP hint
  simp only [Finset.sum_empty, zero_div, add_zero, fieldTerm_rat] at key
  -- from a height bound to the box
  have hM : (1 : ℝ) ≤ ((max (ht g) 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have box : ∀ x : ℤ, AbcStatement.absoluteLogHeight (x : ℚ) ≤
      (g.totalDegree : ℝ) ^ 2 ^ 420 * (Hr + 1) → |x| ≤ boxRad g := by
    intro x hx
    rw [absLogHeight_intCast] at hx
    have hpos : (0 : ℝ) < ((max x.natAbs 1 : ℕ) : ℝ) := by positivity
    have h1 := (Real.log_le_iff_le_exp hpos).1 hx
    set N : ℕ := g.totalDegree ^ 2 ^ 420
    have hN : (g.totalDegree : ℝ) ^ 2 ^ 420 = (N : ℝ) := by simp [N]
    rw [hN, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by linarith)] at h1
    have h2 : ((max (ht g) 1 : ℕ) : ℝ) * Real.exp 1 ≤ 3 * ((max (ht g) 1 : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      nlinarith
    have h3 : ((max x.natAbs 1 : ℕ) : ℝ) ≤ ((boxRad g : ℕ) : ℝ) := by
      refine h1.trans ?_
      calc (((max (ht g) 1 : ℕ) : ℝ) * Real.exp 1) ^ N ≤ (3 * ((max (ht g) 1 : ℕ) : ℝ)) ^ N :=
            pow_le_pow_left₀ (by positivity) h2 N
        _ = ((boxRad g : ℕ) : ℝ) := by simp [boxRad, N, max_comm]
    have h4 : max x.natAbs 1 ≤ boxRad g := by exact_mod_cast h3
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (le_max_left _ _).trans h4
  exact ⟨box a (by simpa using key 0), box b (by simpa using key 1)⟩

end Smale5
