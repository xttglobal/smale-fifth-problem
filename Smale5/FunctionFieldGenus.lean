/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Defs
import Statements.EffectiveMordellSharp
import P.M90260
import P.M09545
import P.M03906
import P.M54283

/-!
# (B1) `RiemannGenus`, proved from the function-field library of project-06

The statement is `Smale5.RiemannGenus` (`Smale5/Defs.lean`), with `Type'` from project-06's statement
file `Statements.EffectiveMordellSharp`.

Function field: `Ω = Frac(ℚ̄[X₀,X₁]/(G))` (`G` irreducible, hence prime: the quotient is a domain).
Genus: Riemann's theorem `w563048.V.w685223`, via `w973904` (plane-curve data ⇒ function field of one
variable). Places at infinity: finite by `w042603` (divisor of a function is a finsupp), nonempty by the
place where `x⁻¹` vanishes (`w141057`).
-/

noncomputable section

open EffectiveMordellSharp.Arithmetic.PlaneModel EffectiveMordellSharp.Arithmetic.IntegralPoints
open IntermediateField

namespace Smale5B

open Smale5

section FF

variable (G : MvPolynomial (Fin 2) Qbar)

/-- The coordinate ring `ℚ̄[X₀,X₁]/(G)`. -/
abbrev Coord : Type := MvPolynomial (Fin 2) Qbar ⧸ Ideal.span {G}

/-- The function field `Frac(ℚ̄[X₀,X₁]/(G))`. -/
abbrev FF : Type := FractionRing (Coord G)

variable {G}

theorem span_isPrime (hG : Irreducible G) : (Ideal.span {G}).IsPrime :=
  (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime

instance coord_isDomain [Fact (Irreducible G)] : IsDomain (Coord G) :=
  Ideal.Quotient.isDomain_iff_prime _ |>.2 (span_isPrime (Fact.out))

/-- The map `ℚ̄[X₀,X₁] → Ω`. -/
def toFF (G : MvPolynomial (Fin 2) Qbar) [Fact (Irreducible G)] : MvPolynomial (Fin 2) Qbar →ₐ[Qbar] FF G :=
  (IsScalarTower.toAlgHom Qbar (Coord G) (FF G)).comp (Ideal.Quotient.mkₐ Qbar (Ideal.span {G}))

variable [Fact (Irreducible G)]

omit [Fact (Irreducible G)] in
theorem toFF_injective_coord [Fact (Irreducible G)] : Function.Injective (algebraMap (Coord G) (FF G)) :=
  IsFractionRing.injective _ _

theorem toFF_eq_zero_iff (q : MvPolynomial (Fin 2) Qbar) : toFF G q = 0 ↔ G ∣ q := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    apply toFF_injective_coord (G := G)
    simpa [toFF] using h
  · intro h; simp [toFF, h]

theorem toFF_eq_aeval (q : MvPolynomial (Fin 2) Qbar) :
    toFF G q = MvPolynomial.aeval ![toFF G (MvPolynomial.X 0), toFF G (MvPolynomial.X 1)] q := by
  have : (toFF G : MvPolynomial (Fin 2) Qbar →ₐ[Qbar] FF G) =
      MvPolynomial.aeval ![toFF G (MvPolynomial.X 0), toFF G (MvPolynomial.X 1)] := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp
  exact DFunLike.congr_fun this q

theorem degreeOf_one_aeval_X0 (p : Polynomial Qbar) :
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) Qbar) p).degreeOf 1 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact Nat.le_zero.1 ((MvPolynomial.degreeOf_add_le _ _ _).trans (by simp [hp, hq]))
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    refine Nat.le_zero.1 ((MvPolynomial.degreeOf_mul_le _ _ _).trans ?_)
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.degreeOf_C, zero_add]
    refine (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
    classical
    simp [MvPolynomial.degreeOf_X]

theorem transcendental_x (hy : 1 ≤ G.degreeOf 1) :
    Transcendental Qbar (toFF G (MvPolynomial.X 0)) := by
  rintro ⟨p, hp, hpx⟩
  set q := Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) Qbar) p
  have hq : toFF G q = 0 := by
    rw [show toFF G q = Polynomial.aeval (toFF G (MvPolynomial.X 0)) p from
      (Polynomial.aeval_algHom_apply _ _ _).symm]
    exact hpx
  have hq0 : q ≠ 0 := by
    intro h
    apply hp
    have := congrArg (MvPolynomial.aeval (R := Qbar) ![(Polynomial.X : Polynomial Qbar), 0]) h
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at this
    simpa using this
  obtain ⟨H, hH⟩ := (toFF_eq_zero_iff q).1 hq
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH; exact hq0 hH
  have := MvPolynomial.degreeOf_mul_eq (n := (1 : Fin 2)) (Fact.out : Irreducible G).ne_zero hH0
  rw [← hH, degreeOf_one_aeval_X0] at this
  omega

theorem adjoin_eq_top :
    Qbar⟮toFF G (MvPolynomial.X 0), toFF G (MvPolynomial.X 1)⟯ = ⊤ := by
  set K := Qbar⟮toFF G (MvPolynomial.X 0), toFF G (MvPolynomial.X 1)⟯
  have hmem : ∀ q : MvPolynomial (Fin 2) Qbar, toFF G q ∈ K := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simpa using K.algebraMap_mem a
    | add p q hp hq => simpa using K.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine K.mul_mem hp ?_
      fin_cases i
      · exact subset_adjoin _ _ (by simp)
      · exact subset_adjoin _ _ (by simp)
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Coord G)) z
  show IsLocalization.mk' (FF G) a s ∈ K
  rw [IsFractionRing.mk'_eq_div]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (s : Coord G)
  rw [← hb]
  exact K.div_mem (hmem a) (hmem b)

theorem aeval_G : MvPolynomial.aeval ![toFF G (MvPolynomial.X 0), toFF G (MvPolynomial.X 1)] G = 0 := by
  rw [← toFF_eq_aeval, toFF_eq_zero_iff]

end FF

open w439130.w845435 w563048.V

/-- The genus bridge: `w541206` of the function-field library is the statement file's `Genus`. -/
theorem genus_of_w541206 {Ω : Type} [Field Ω] [Algebra Qbar Ω] {g : ℕ} (h : w563048.V.w541206 Qbar Ω g) :
    Genus Ω g := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun D hD => ?_⟩
  refine Eq.trans ?_ (hN D hD)
  congr 2
  exact congrArg (fun M : Submodule Qbar Ω => Module.finrank Qbar M) (Submodule.span_eq (w169090 D))

/-- The pole set of `x` or `y` is finite and nonempty, for function-field data. -/
theorem poles_finite {Ω : Type} [Field Ω] [Algebra Qbar Ω] [w523590 Qbar Ω] (x y : Ω) :
    {v : Place Ω | 1 < v.1 x ∨ 1 < v.1 y}.Finite := by
  show {v : v921748 Qbar Ω | 1 < v.1 x ∨ 1 < v.1 y}.Finite
  have hsub : ∀ z : Ω, {v : v921748 Qbar Ω | 1 < v.1 z} ⊆ ((w269440 Qbar z).support : Set (v921748 Qbar Ω)) := by
    intro z v hv
    have hz : z ≠ 0 := by rintro rfl; simp at hv
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, w042603]
    intro h0
    have := v921748.w719894 (k := Qbar) v hz
    rw [h0] at this
    simp only [Set.mem_ofPred_eq] at hv
    rw [this] at hv
    simp at hv
  exact ((w269440 Qbar x).support.finite_toSet.subset (hsub x)).union
    ((w269440 Qbar y).support.finite_toSet.subset (hsub y)) |>.subset fun v hv => hv

/-- **Main lemma.** An irreducible `G ∈ ℚ̄[X₀,X₁]` of positive `X₁`-degree is of some type `(g, n)` with `n ≥ 1`. -/
theorem exists_type (G : MvPolynomial (Fin 2) Qbar) (hG : Irreducible G) (hy : 1 ≤ G.degreeOf 1) :
    ∃ g n : ℕ, Type' G g n ∧ 1 ≤ n := by
  have : Fact (Irreducible G) := ⟨hG⟩
  set x := toFF G (MvPolynomial.X 0)
  set y := toFF G (MvPolynomial.X 1)
  have hx : Transcendental Qbar x := transcendental_x hy
  obtain ⟨C, hCt, -⟩ := w973904 G x y 0 hx adjoin_eq_top aeval_G hG
  have : w523590 Qbar (FF G) := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  obtain ⟨g, hg⟩ := w685223 (k := Qbar) (F := FF G)
  have hfin := poles_finite (Ω := FF G) x y
  refine ⟨g, {v : Place (FF G) | 1 < v.1 x ∨ 1 < v.1 y}.ncard,
    ⟨hG, FF G, inferInstance, inferInstance, x, y, hx, adjoin_eq_top, aeval_G, genus_of_w541206 hg,
      hfin.cast_ncard_eq.symm⟩, ?_⟩
  -- a place where `x⁻¹ = C.t` vanishes is a pole of `x`
  have htr : Transcendental Qbar (x⁻¹) := by
    have := C.transcendental; rwa [hCt, map_zero, sub_zero] at this
  obtain ⟨P, hP⟩ := w141057 (k := Qbar) (F := FF G) htr 0
  rw [map_zero, sub_zero, map_inv₀] at hP
  have hx0 : P.1 x ≠ 0 := (Valuation.ne_zero_iff _).2 fun h => hx (h ▸ isAlgebraic_zero)
  have hpole : 1 < P.1 x := by
    rwa [inv_lt_one₀ (zero_lt_iff.2 hx0)] at hP
  exact (Set.ncard_pos hfin).2 ⟨P, Or.inl hpole⟩

theorem riemannGenus : RiemannGenus := by
  intro f hf _ hy
  refine exists_type _ hf ?_
  have hinj : Function.Injective (Int.castRingHom Qbar) := RingHom.injective_int _
  rw [toQbar, MvPolynomial.degreeOf_def, MvPolynomial.degrees_map_of_injective _ hinj]
  rwa [MvPolynomial.degreeOf_def] at hy

end Smale5B

theorem Smale5.riemannGenus_proof : Smale5.RiemannGenus := Smale5B.riemannGenus
