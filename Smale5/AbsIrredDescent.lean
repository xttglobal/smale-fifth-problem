/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Defs
import Mathlib
import Statements.EffectiveMordellSharp

/-!
# (B4) `NonsingularAbsIrred` (Lemma 2.2): Mathlib only

The statement is `Smale5.NonsingularAbsIrred` (`Smale5/Defs.lean`).

Proof (no Galois orbits). Let `F = f` over `ℚ̄` and `P = (a, b)` the non-singular rational point.
Some irreducible factor `h` of `F` vanishes at `P` (UFD); write `F = h k`. Then `k(P) ≠ 0`, since
otherwise `∇F(P) = k(P)∇h(P) + h(P)∇k(P) = 0`. Normalise `h` so that one coefficient is `1`. For
`σ ∈ Gal(ℚ̄/ℚ)`, `σh` is irreducible, divides `σF = F` and vanishes at `σP = P`; it does not divide `k`
(as `k(P) ≠ 0`), so `σh ∣ h`, `σh = c h` with `c` constant, and `c = 1` by the normalised coefficient.
So `σh = h`, hence `σk = k`, so `h, k` have rational coefficients (`InfiniteGalois.mem_range_algebraMap_iff_fixed`):
`h = h₀`, `k = k₀` over `ℚ` with `f = h₀ k₀`. Irreducibility of `f` over `ℚ` and `h` not a unit give `k₀`
a unit, so `F ~ h` is irreducible.
-/

noncomputable section

open EffectiveMordellSharp.Arithmetic.PlaneModel

namespace Smale5B

open Smale5

instance : IsGalois ℚ Qbar := inferInstance

open MvPolynomial

/-- `ψ := algebraMap ℚ ℚ̄`. -/
abbrev ψ : ℚ →+* Qbar := algebraMap ℚ Qbar

theorem toQbar_eq (f : MvPolynomial (Fin 2) ℤ) : toQbar f = map ψ (toQ f) := by
  rw [toQbar, toQ, map_map, RingHom.ext_int (ψ.comp (Int.castRingHom ℚ)) (Int.castRingHom Qbar)]

theorem eval_map_rat (p : MvPolynomial (Fin 2) ℚ) (a b : ℚ) :
    eval ![ψ a, ψ b] (map ψ p) = ψ (eval ![a, b] p) := by
  have : (eval ![ψ a, ψ b]).comp (map ψ) = ψ.comp (eval ![a, b]) :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp)
  exact RingHom.congr_fun this p

theorem eval_galois (σ : Qbar ≃ₐ[ℚ] Qbar) (h : MvPolynomial (Fin 2) Qbar) (a b : ℚ) :
    eval ![ψ a, ψ b] (map (σ : Qbar →+* Qbar) h) = σ (eval ![ψ a, ψ b] h) := by
  have : (eval ![ψ a, ψ b]).comp (map (σ : Qbar →+* Qbar)) = (σ : Qbar →+* Qbar).comp (eval ![ψ a, ψ b]) :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp [ψ])
  exact RingHom.congr_fun this h

theorem map_galois_toQbar (σ : Qbar ≃ₐ[ℚ] Qbar) (f : MvPolynomial (Fin 2) ℤ) :
    map (σ : Qbar →+* Qbar) (toQbar f) = toQbar f := by
  rw [toQbar, map_map, RingHom.ext_int ((σ : Qbar →+* Qbar).comp (Int.castRingHom Qbar)) (Int.castRingHom Qbar)]

theorem mem_range_of_fixed (h : MvPolynomial (Fin 2) Qbar)
    (hfix : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, map (σ : Qbar →+* Qbar) h = h) : ∃ h₀, map ψ h₀ = h := by
  have : h ∈ Set.range (map ψ) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hc
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have := congrArg (fun p : MvPolynomial (Fin 2) Qbar => p.coeff s) (hfix σ)
    simpa [coeff_map] using this
  exact this

/-- **(B4) Lemma 2.2.** -/
theorem nonsingularAbsIrred : NonsingularAbsIrred := by
  intro f hirr a b ⟨hP, hns⟩
  classical
  set F := toQbar f with hFdef
  have hFeq : F = map ψ (toQ f) := toQbar_eq f
  have hinj : Function.Injective (map (σ := Fin 2) ψ) := map_injective _ ψ.injective
  have hFP : eval ![ψ a, ψ b] F = 0 := by rw [hFeq, eval_map_rat, hP, map_zero]
  have hF0 : F ≠ 0 := by
    rw [hFeq]; intro h; exact hirr.ne_zero (hinj (by rw [h, map_zero]))
  -- an irreducible factor through `P`
  obtain ⟨h1, hh1, hh1P⟩ : ∃ h ∈ UniqueFactorizationMonoid.factors F, eval ![ψ a, ψ b] h = 0 := by
    obtain ⟨u, hu⟩ := (UniqueFactorizationMonoid.factors_prod hF0)
    have := congrArg (eval ![ψ a, ψ b]) hu
    rw [map_mul, hFP, map_multiset_prod, mul_eq_zero] at this
    rcases this with h | h
    · obtain ⟨c, hc, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
      exact ⟨c, hc, e⟩
    · exact absurd h ((u.isUnit.map (eval ![ψ a, ψ b])).ne_zero)
  have hirr1 : Irreducible h1 := UniqueFactorizationMonoid.irreducible_of_factor _ hh1
  -- normalise one coefficient to `1`
  obtain ⟨s, hs⟩ : ∃ s, h1.coeff s ≠ 0 := by
    by_contra hc; push Not at hc; exact hirr1.ne_zero (MvPolynomial.ext _ _ hc)
  set h := C (h1.coeff s)⁻¹ * h1 with hhdef
  have hunit : IsUnit (C (h1.coeff s)⁻¹ : MvPolynomial (Fin 2) Qbar) :=
    (isUnit_iff_ne_zero.2 (inv_ne_zero hs)).map C
  have hirr' : Irreducible h := (irreducible_isUnit_mul hunit).2 hirr1
  have hcs : h.coeff s = 1 := by rw [hhdef, coeff_C_mul, inv_mul_cancel₀ hs]
  have hhP : eval ![ψ a, ψ b] h = 0 := by rw [hhdef, map_mul, hh1P, mul_zero]
  obtain ⟨k, hk⟩ : h ∣ F := hunit.mul_left_dvd.2 (UniqueFactorizationMonoid.dvd_of_mem_factors hh1)
  clear_value h
  -- `k(P) ≠ 0`, by non-singularity
  have hkP : eval ![ψ a, ψ b] k ≠ 0 := by
    intro hk0
    have hgrad : ∀ i, eval ![ψ a, ψ b] (pderiv i F) = 0 := by
      intro i
      rw [hk, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hhP, hk0,
        zero_mul, zero_mul, add_zero]
    have hgradQ : ∀ i, eval ![a, b] (pderiv i (toQ f)) = 0 := by
      intro i
      have := hgrad i
      rw [hFeq, pderiv_map, eval_map_rat] at this
      exact ψ.injective (by rw [this, map_zero])
    rcases hns with h0 | h0
    · exact h0 (hgradQ 0)
    · exact h0 (hgradQ 1)
  have hh0 : h ≠ 0 := hirr'.ne_zero
  -- `σ h = h` and `σ k = k` for every `σ`
  have hfix : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, map (σ : Qbar →+* Qbar) h = h ∧ map (σ : Qbar →+* Qbar) k = k := by
    intro σ
    have hσF : map (σ : Qbar →+* Qbar) h * map (σ : Qbar →+* Qbar) k = h * k := by
      rw [← map_mul, ← hk, hFdef, map_galois_toQbar]
    have hσirr : Irreducible (map (σ : Qbar →+* Qbar) h) :=
      (MulEquiv.irreducible_iff (MvPolynomial.mapEquiv (Fin 2) (σ : Qbar ≃+* Qbar))).2 hirr'
    have hσP : eval ![ψ a, ψ b] (map (σ : Qbar →+* Qbar) h) = 0 := by rw [eval_galois, hhP, map_zero]
    have hdvd : map (σ : Qbar →+* Qbar) h ∣ h * k := ⟨_, hσF.symm⟩
    rcases hσirr.prime.dvd_or_dvd hdvd with hd | hd
    · obtain ⟨u, hu⟩ := Irreducible.associated_of_dvd hσirr hirr' hd
      obtain ⟨r, -, hr⟩ := (isUnit_iff_eq_C_of_isReduced).1 u.isUnit
      have hc := congrArg (fun p : MvPolynomial (Fin 2) Qbar => p.coeff s) hu
      rw [hr, mul_comm, coeff_C_mul, coeff_map, hcs, map_one, mul_one] at hc
      have hσh : map (σ : Qbar →+* Qbar) h = h := by
        have := hu; rw [hr, hc, C_1, mul_one] at this; exact this
      refine ⟨hσh, ?_⟩
      rw [hσh] at hσF
      exact mul_left_cancel₀ hh0 hσF
    · obtain ⟨m, hm⟩ := hd
      exact absurd (by rw [hm, map_mul, hσP, zero_mul]) hkP
  obtain ⟨h₀, hh₀⟩ := mem_range_of_fixed h fun σ => (hfix σ).1
  obtain ⟨k₀, hk₀⟩ := mem_range_of_fixed k fun σ => (hfix σ).2
  have hfac : toQ f = h₀ * k₀ := hinj (by rw [map_mul, hh₀, hk₀, ← hFeq, hk])
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · exact absurd (hh₀ ▸ hu.map (map ψ)) hirr'.not_isUnit
  · show Irreducible F
    rw [hk]
    exact (irreducible_mul_isUnit (hk₀ ▸ hu.map (map ψ))).2 hirr'

end Smale5B

theorem Smale5.nonsingularAbsIrred_proof : Smale5.NonsingularAbsIrred := Smale5B.nonsingularAbsIrred
