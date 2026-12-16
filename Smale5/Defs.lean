/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Statements.EffectiveMordellSharp

/-!
# Smale's 5th problem: definitions and the named hypotheses

Everything Theorem A (Part I of the paper) imports is stated here as a `Prop`:

* (H1) `EffectiveMordellSharp.AllDegrees` (Alpöge and collaborator; project-06, module
  `Statements.EffectiveMordellSharp`), used through its conjunct `Siegel` with `K = ℚ`, `S = ∅`.
* (H2) `Poulakis`: Poulakis, Acta Arith. 86 (1998), Theorem 2.3 for `K = ℚ`, with the birationality of
  the parametrisation (his §5.2).
* (G) `Gauss.GaussCycle` (in `Smale5/GaussNonsplit.lean`): Gauss's theorem on the principal cycle
  (Lagarias, arXiv math/0611209v2, Proposition 5.1).
* (B1)–(B4), geometric facts that Mathlib lacks (function fields of curves, their places and genus,
  normalisation): `RiemannGenus`, `PolesArePlaces`, `LiftNonsingular`, and the Galois-descent
  statement `NonsingularAbsIrred` (Lemma 2.2). They are proved in `FunctionFieldGenus.lean`,
  `FunctionFieldPoles.lean`, `FunctionFieldLift.lean` and `AbsIrredDescent.lean`.
-/

noncomputable section

open Polynomial IntermediateField

namespace Smale5

/-- `ℚ̄`, as in the statement file `Statements.EffectiveMordellSharp`. -/
abbrev Qbar : Type := EffectiveMordellSharp.Arithmetic.PlaneModel.AlgebraicNumbers

/-- Equality in `ℚ̄` is decided classically (used only to count distinct roots). -/
noncomputable instance : DecidableEq Qbar := Classical.decEq _

/-- `f` vanishes at a point of `ℤ²`. -/
def HasIntZero (f : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ a b : ℤ, MvPolynomial.eval ![a, b] f = 0

/-- `f` over `ℚ`. -/
def toQ (f : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) f

/-- `f` over `ℚ̄`. -/
def toQbar (f : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) Qbar :=
  MvPolynomial.map (Int.castRingHom Qbar) f

/-- `f` is absolutely irreducible: irreducible in `ℚ̄[x, y]`. -/
def AbsIrred (f : MvPolynomial (Fin 2) ℤ) : Prop := Irreducible (toQbar f)

/-- The height of `f`: the largest absolute value of a coefficient. -/
def ht (f : MvPolynomial (Fin 2) ℤ) : ℕ := f.support.sup fun s => (f.coeff s).natAbs

/-- `(a, b) ∈ ℚ²` is a non-singular point of the affine curve `f = 0`. -/
def NonsingularAt (f : MvPolynomial (Fin 2) ℤ) (a b : ℚ) : Prop :=
  MvPolynomial.eval ![a, b] (toQ f) = 0 ∧
    (MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 (toQ f)) ≠ 0 ∨
      MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 (toQ f)) ≠ 0)

/-- `Ω = ℚ̄(x, y)` with `x` transcendental and `f(x, y) = 0`: `Ω` is the function field of the
curve `f = 0` over `ℚ̄` (the data of `Type'` and `HasLargeHeight` in `Statements.EffectiveMordellSharp`). -/
def FFData (f : MvPolynomial (Fin 2) ℤ) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (x y : Ω) : Prop :=
  Transcendental Qbar x ∧ Qbar⟮x, y⟯ = ⊤ ∧ MvPolynomial.aeval ![x, y] (toQbar f) = 0

/-! ### Binary forms -/

/-- The value at `(u, v)` of the binary form of degree `m` attached to `p`:
`∑_{i ≤ m} pᵢ uⁱ v^{m-i}` (Mathlib's `Polynomial.homogenize`). -/
def hev {R : Type*} [CommRing R] (p : R[X]) (m : ℕ) (u v : R) : R :=
  MvPolynomial.eval ![u, v] (p.homogenize m)

/-! ### Parametrisations by integer polynomials -/

/-- The rational function `p / q ∈ ℚ(T)`. -/
def ratOf (p q : ℤ[X]) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) /
    algebraMap ℚ[X] (RatFunc ℚ) (q.map (Int.castRingHom ℚ))

/-- A pair of rational functions `P = a/b`, `Q = a'/b'` with integer polynomials and formal degrees
`m`, `m'`. -/
structure IParam where
  a : ℤ[X]
  b : ℤ[X]
  m : ℕ
  a' : ℤ[X]
  b' : ℤ[X]
  m' : ℕ

namespace IParam

/-- `P = a / b`. -/
def P (w : IParam) : RatFunc ℚ := ratOf w.a w.b
/-- `Q = a' / b'`. -/
def Q (w : IParam) : RatFunc ℚ := ratOf w.a' w.b'

end IParam

/-- `a/b` is in lowest terms over `ℚ` and has degree exactly `m` (as a map `ℙ¹ → ℙ¹`): `a, b`
coprime in `ℚ[T]`, `b ≠ 0`, both of degree `≤ m`, one of them of degree `m`. Then the binary forms
`A(u,v) = hev a m u v`, `B(u,v) = hev b m u v` have no common zero on `ℙ¹(ℚ̄)`. -/
def LowestTerms (a b : ℤ[X]) (m : ℕ) : Prop :=
  a.natDegree ≤ m ∧ b.natDegree ≤ m ∧ (a.coeff m ≠ 0 ∨ b.coeff m ≠ 0) ∧ b ≠ 0 ∧
    IsCoprime (a.map (Int.castRingHom ℚ)) (b.map (Int.castRingHom ℚ))

namespace IParam

/-- Both `P` and `Q` are written in lowest terms with their degrees. -/
def Reduced (w : IParam) : Prop := LowestTerms w.a w.b w.m ∧ LowestTerms w.a' w.b' w.m'

/-- `f(P, Q) = 0` in `ℚ(T)`. -/
def OnCurve (f : MvPolynomial (Fin 2) ℤ) (w : IParam) : Prop :=
  MvPolynomial.aeval ![w.P, w.Q] (toQ f) = 0

/-- `ℚ(P, Q) = ℚ(T)`: the map `T ↦ (P(T), Q(T))` is birational onto its image. -/
def Birational (w : IParam) : Prop := ℚ⟮w.P, w.Q⟯ = ⊤

/-- The number of points of `ℙ¹(ℚ̄)` at which `P` or `Q` has a pole (for `w` reduced): the distinct
roots in `ℚ̄` of `b b'`, plus one if `T = ∞` is a pole of `P` or `Q`. -/
def poleCount (w : IParam) : ℕ :=
  ((w.b * w.b').map (Int.castRingHom Qbar)).roots.toFinset.card +
    if w.b.coeff w.m = 0 ∨ w.b'.coeff w.m' = 0 then 1 else 0

end IParam

/-! ### The named hypotheses -/

open EffectiveMordellSharp.Arithmetic.PlaneModel EffectiveMordellSharp.Arithmetic.IntegralPoints

/-- Poulakis's degree bound `30 N³`. -/
def poulakisDegBound (N : ℕ) : ℕ := 30 * N ^ 3

/-- Poulakis's height bound `(9 N^{5N+4} H(F))^{3·10⁷ N³¹}` (for `K = ℚ`, where `|D_K| = 1`). -/
def poulakisHtBound (N Hf : ℕ) : ℕ := (9 * N ^ (5 * N + 4) * Hf) ^ (3 * 10 ^ 7 * N ^ 31)

/-- **(H2) Poulakis 1998, Theorem 2.3** (with `K = ℚ`), with the birationality of the
parametrisation read from his §5.2, specialised to an affine non-singular rational point.
For `f ∈ ℤ[x, y]` absolutely irreducible of total degree `N ≥ 2` whose curve has genus `0` and a
non-singular rational point, `f(X, Y) = 0` has a birational parametrisation
`X = g₁/g₂, Y = g₃/g₄` with `deg gᵢ < 30N³` and `H(gᵢ) < (9 N^{5N+4} H(F))^{3·10⁷ N³¹}`.
The projective height `H(gᵢ)` of a polynomial over `ℚ` is the largest absolute value of a
coefficient of its primitive integer multiple; so `gᵢ = ρᵢ gᵢ'` with `gᵢ' ∈ ℤ[T]` of coefficients
`< ` the bound, and `X = λ₁ g₁'/g₂'`, `Y = λ₂ g₃'/g₄'` with `λ₁ = ρ₁/ρ₂`, `λ₂ = ρ₃/ρ₄ ∈ ℚ^×`.
`H(F) ≤ ht f`, and the bound is increasing in `H(F)`. -/
def Poulakis : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℤ, AbsIrred f → 2 ≤ f.totalDegree →
    (∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Qbar Ω) (x y : Ω), FFData f Ω x y ∧ Genus Ω 0) →
    (∃ a b : ℚ, NonsingularAt f a b) →
    ∃ g : Fin 4 → ℤ[X], (∀ i, (g i).natDegree < poulakisDegBound f.totalDegree) ∧
      (∀ i k, ((g i).coeff k).natAbs < poulakisHtBound f.totalDegree (ht f)) ∧ g 1 ≠ 0 ∧ g 3 ≠ 0 ∧
      ∃ l₁ l₂ : ℚ, l₁ ≠ 0 ∧ l₂ ≠ 0 ∧
        MvPolynomial.aeval ![RatFunc.C l₁ * ratOf (g 0) (g 1), RatFunc.C l₂ * ratOf (g 2) (g 3)]
            (toQ f) = 0 ∧
        ℚ⟮RatFunc.C l₁ * ratOf (g 0) (g 1), RatFunc.C l₂ * ratOf (g 2) (g 3)⟯ = ⊤

/-- The binary quadratic Diophantine problem: `c₀x² + c₁xy + c₂y² + c₃x + c₄y + c₅ = 0` has a
solution in `ℤ²`. -/
def BQPred (c : Fin 6 → ℤ) : Prop :=
  ∃ x y : ℤ, c 0 * x ^ 2 + c 1 * x * y + c 2 * y ^ 2 + c 3 * x + c 4 * y + c 5 = 0


/-- **(B1) Riemann's theorem for the function field of `f`.** An absolutely irreducible
`f` in which both variables occur defines a function field `ℚ̄(C)` of some genus `g`, with finitely
many places `n` at which `x` or `y` has a pole, and `n ≥ 1` (the non-constant function `x` has a
pole). Mathlib has no function fields of curves, no Riemann–Roch. -/
def RiemannGenus : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℤ, AbsIrred f → 1 ≤ f.degreeOf 0 → 1 ≤ f.degreeOf 1 →
    ∃ g n : ℕ, Type' (toQbar f) g n ∧ 1 ≤ n

/-- **(B2) Lemma 2.4(ii), places at infinity of a rational curve.** If `(P, Q)` is a
birational parametrisation of `f = 0` (in lowest terms), the function field is `ℚ̄(T)`, its places
are the points of `ℙ¹(ℚ̄)`, and the places where `x` or `y` has a pole are the points where `P` or
`Q` has one. (Only `≤` is stated.) Mathlib has no classification of the places of `ℚ̄(T)`. -/
def PolesArePlaces : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℤ, AbsIrred f → 1 ≤ f.degreeOf 0 → 1 ≤ f.degreeOf 1 →
    ∀ w : IParam, w.Reduced → w.OnCurve f → w.Birational →
    ∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] (x y : Ω), FFData f Ω x y →
      (w.poleCount : ℕ∞) ≤ {v : Place Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard

/-- **(B3) Lemma 2.4(iii), lifting non-singular points.** A birational parametrisation
`ℙ¹ → C̄` is the normalisation of `C̄`, an isomorphism over the non-singular locus; the preimage of
a non-singular rational point is one Galois-fixed point `t = (u : v) ∈ ℙ¹(ℚ)`, at which `P` and
`Q` are regular. Mathlib has no normalisation of curves. -/
def LiftNonsingular : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℤ, AbsIrred f → 1 ≤ f.degreeOf 0 → 1 ≤ f.degreeOf 1 →
    ∀ w : IParam, w.Reduced → w.OnCurve f → w.Birational →
    ∀ a b : ℚ, NonsingularAt f a b →
      ∃ u v : ℤ, IsCoprime u v ∧ hev w.b w.m u v ≠ 0 ∧ hev w.b' w.m' u v ≠ 0 ∧
        ((hev w.a w.m u v : ℤ) : ℚ) = a * ((hev w.b w.m u v : ℤ) : ℚ) ∧
        ((hev w.a' w.m' u v : ℤ) : ℚ) = b * ((hev w.b' w.m' u v : ℤ) : ℚ)

/-- **(B4) Lemma 2.2.** If `f` is irreducible over `ℚ` but not over `ℚ̄`, every rational
point of `f = 0` is singular (the `Gal(ℚ̄/ℚ)`-conjugate components all pass through it). Stated
in the contrapositive form; proved in `AbsIrredDescent.lean` by Galois descent of the coefficients
of a factor. -/
def NonsingularAbsIrred : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℤ, Irreducible (toQ f) → ∀ a b : ℚ, NonsingularAt f a b → AbsIrred f

end Smale5
