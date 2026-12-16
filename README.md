# A fully explicit solution to Smale's fifth problem

Paper: *A fully explicit solution to Smale's fifth problem* ([doi:10.5281/zenodo.25278146](https://doi.org/10.5281/zenodo.25278146)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 proof of the criterion on which the algorithm of Theorem A of the paper rests: a polynomial f ∈ ℤ[x, y] has a zero in ℤ² if and only if f = 0 or the integer model of one of its irreducible factors over ℚ satisfies the finite criterion of steps D2–D6 of the algorithm, in the form stated in Lean (how its search sets differ from those written in the paper is stated under Scope). The equivalence is proved in three forms: for the criterion as defined; with every quantifier of the criterion ranging over an explicit finite set; and with each binary quadratic question of step D6 answered by an explicit procedure (linear Diophantine systems, and for an irreducible quadratic pole form the procedure of Theorem B, whose correctness is also proved). The effective Siegel theorem is not assumed: it is the Lean theorem of Alpöge and his collaborator, imported from their development project-06. The only hypotheses are two published theorems, Poulakis's parametrisation theorem (with the birationality of his parametrisation) and, for the third form only, Gauss's theorem on the principal cycle. The running-time bound of Theorem A is not formalised (see Scope).

## Build

```sh
./build.sh PATH/TO/project-06    # build, then run Axioms.lean
```

This repository is built against a built copy of project-06 (see Dependency below), without Lake: `build.sh` compiles each module with `lean -o`, in dependency order, with `LEAN_PATH` listing the build directories of project-06 and of its packages (Mathlib and its dependencies) and this repository's output directory `.lake/build/lib/lean`. Nothing in project-06 is written. This is the method that was tested (`VERIFY.md`). There is no lakefile: declaring project-06 as a Lake dependency would let Lake manage and possibly rebuild that 6,000-module development, and that route has not been tested.

`lean` must be Lean v4.34.1 (with elan, the `lean-toolchain` file of this repository selects it). After the build, `build.sh` elaborates `Axioms.lean`, which runs `#print axioms` on every declaration in the table below, and fails unless each depends only on `propext`, `Classical.choice` and `Quot.sound`. `#print axioms` covers the whole dependency closure, including the proof of the effective Siegel theorem in project-06. With a 6 GiB memory cap, on one core of a shared machine, the build took about 15 minutes. To replay a module `M` in the Lean kernel after the build, run `leanchecker -v M` with the `LEAN_PATH` that `build.sh` sets. `VERIFY.md` records the verification of this repository: build, axioms, and a kernel replay of 14 of its 16 modules (all but `Smale5.Closed` and the root `Smale5`, whose imports include the whole proof in project-06 and need more than 32 GiB of memory to replay).

## Results

Theorem, lemma and step numbers refer to the paper (steps D0–D6 and Lemmas 2.x are in its Part I, Theorem B in Part II, Lemmas B1–B5 in Parts II and III). All declarations are in the namespace `Smale5` except `w638209.w765667`, and their files are in `Smale5/`.

| Result in the paper | Lean declaration | File |
|---|---|---|
| Theorem A, correctness: f has an integer zero iff f = 0 or some factor satisfies the criterion of steps D2–D6 | `smale5_closed` | `Closed.lean` |
| Theorem A, correctness, with every quantifier of the criterion over an explicit finite set | `smale5_fin_closed` | `Closed.lean` |
| Theorem A, correctness, with each binary quadratic question of step D6 decided by `D6Data.sysDec` (Theorem B's procedure for an irreducible quadratic pole form), under (G) | `smale5_dec_closed` | `Closed.lean` |
| The same three statements with (H1) and the function-field facts (B1)–(B4) as explicit hypotheses; the decision as a `Decidable` term; completeness of the criterion for one factor | `smale5`, `smale5_fin`, `smale5_dec`, `decideHasIntZero`, `criterion_of_zero` | `Main.lean` |
| The sizes of the finite sets of the Lean criterion (not the counts of Part IV, which are for the sets of Part I) | `smale5_search_bounds` | `Main.lean` |
| (H1), the effective Siegel theorem of Alpöge and his collaborator | `w638209.w765667 : EffectiveMordellSharp.AllDegrees` | project-06, module `Statements.EffectiveMordellSharpProvedB` |
| Lemma 2.2: a curve irreducible over ℚ with a non-singular rational point is absolutely irreducible (B4) | `nonsingularAbsIrred_proof` | `AbsIrredDescent.lean` |
| The function field of an absolutely irreducible curve has a genus and n ≥ 1 places at infinity (B1) | `riemannGenus_proof` | `FunctionFieldGenus.lean` |
| Lemma 2.4(ii), one inequality: every pole of a birational parametrisation is a place at infinity (B2) | `polesArePlaces_proof` | `FunctionFieldPoles.lean` |
| Lemma 2.4(iii): a non-singular rational point lifts to a rational parameter at which the parametrisation is regular (B3) | `liftNonsingular_proof` | `FunctionFieldLift.lean` |
| Lemma 2.3, with x and y exchanged: the resultant Res_x(g, ∂g/∂x) of step D3 is nonzero | `singRes_ne_zero` | `Singular.lean` |
| Lemma 2.4(iv) with Lemma 2.6(i): integral values at a regular parameter give an integer zero | `point_of_intValues` | `Param.lean` |
| Lemma 2.6(ii), with the explicit bound `resBound` | `natAbs_hev_le_resBound` | `Forms.lean` |
| Lemma 2.7: denominator forms with at most two distinct roots | `exists_valid_of_poleCount` | `Poles.lean` |
| Step D4: under (H1) every integer point lies in the search box | `siegel_box` | `Siegel.lean` |
| Step D5, completeness: the parametrisation given by (H2) is among those searched | `exists_mem_paramSet` | `Param.lean` |
| Step D6, soundness and completeness of the finite check | `D6Data.intValues_of_check`, `D6Data.check_of_coprime` | `D6.lean` |
| Theorem B, correctness of the procedure (not its step count), under (G) | `Gauss.dec_correct` | `GaussNonsplit.lean` |
| Lemma B1: conversion to the norm form | `Gauss.lemmaB1` | `GaussNonsplit.lean` |
| Lemma B2: the solutions of X² − DY² = K, under (G) | `Gauss.lemmaB2` | `GaussNonsplit.lean` |
| Lemma B3: the reduction operator, (i)–(iii) | `Gauss.rho_c_lt`, `Gauss.rho_B3i`, `Gauss.rho_B3ii`, `Gauss.reduced_of_win` | `GaussNonsplit.lean` |
| Lemma B4(i), first assertion (the right neighbour of a reduced form is reduced), and closure of the computed principal cycle | `Gauss.R_reduced`, `Gauss.cycle_closes` | `GaussNonsplit.lean` |
| Lemma B5: orders in SL(2, ℤ/n) | `Gauss.lemmaB5` | `GaussNonsplit.lean` |

The labels (B1)–(B4) name the four function-field facts, which appear as the hypotheses `B1`–`B4` of `smale5`, `smale5_fin` and `smale5_dec`. They are unrelated to Lemmas B1–B5 of Part II, whose Lean names are `Gauss.lemmaB1` and so on.

## Scope

The three headline theorems `smale5_closed`, `smale5_fin_closed` and `smale5_dec_closed` take as hypotheses, passed as explicit arguments and not as axioms:

- `Smale5.Poulakis` (all three theorems), in `Smale5/Defs.lean`: Poulakis, *Acta Arith.* 86 (1998), Theorem 2.3 over ℚ, with the birationality of the parametrisation, which Poulakis's §5.2 gives in the proof. Exact content: for every `f : MvPolynomial (Fin 2) ℤ` that is absolutely irreducible, of total degree N ≥ 2, whose function field over ℚ̄ has genus 0 (`Genus Ω 0` of the statement file of project-06) and which has a non-singular point (a, b) ∈ ℚ², there are `g : Fin 4 → ℤ[X]` with every degree below `30 N³` and every coefficient below `(9 N^(5N+4) ht f)^(3·10⁷ N³¹)` in absolute value, `g 1 ≠ 0`, `g 3 ≠ 0`, and nonzero l₁, l₂ ∈ ℚ such that P = l₁ g₀/g₁ and Q = l₂ g₂/g₃ satisfy f(P, Q) = 0 in ℚ(T) and ℚ(P, Q) = ℚ(T). Here `ht f` is the largest absolute value of a coefficient of f. The paper states the same theorem for the projective curve; the Lean form asks for an affine non-singular rational point and measures heights by `ht f`, which bounds Poulakis's H(F) from above.
- `Smale5.Gauss.GaussCycle` (only `smale5_dec_closed`), in `Smale5/GaussNonsplit.lean`: Gauss's theorem on the principal cycle in the formulation of Lagarias (arXiv:math/0611209v2, Proposition 5.1). Exact content: for every D > 0 that is not a square, every T ∈ SL(2, ℤ) and every reduced form Q (`Form.Reduced D Q`) with Ĩ_D ∘ T = Q, where Ĩ_D is the reduced identity form, there are an entry (Q⁽ʲ⁾, L_j) of the principal cycle `cycle D` and k ∈ ℤ with Q = Q⁽ʲ⁾ and T = ±Uᵏ L_j, where U = `Umat D` is the fundamental automorph. The cycle and U are those computed by the procedure; `Gauss.cycle_closes` proves that the computed cycle returns to Ĩ_D.

Everything else is proved: (H1) by the Lean proof in project-06, the four function-field facts (B1)–(B4) from the function-field library of project-06 and Mathlib, and Theorem B's correctness from (G).

Not formalised:

- The running time. Lean certifies the criterion and the cardinalities of the finite sets it ranges over (`smale5_search_bounds`); the bound 2^(s^(2^420+1)) of Theorem A, and the step count 2^(20ℓ+60) of Theorem B, are the written proofs of Parts IV and II of the paper. The scalar inequalities of Part IV are checked numerically by `checks/running-time-explicit-check.py`.
- The search sets of Part I. The Lean criterion follows steps D2–D6, but several of its finite sets are chosen differently from those of Part I §3. The factors are the integer models `intModel` of the irreducible factors over ℚ (integer multiples, not necessarily with coprime coefficients). One box, |a|, |b| ≤ `boxRad g` = (3 max(1, ht g))^(δ^(2^420)), serves D2, D4 and the case δ = 1 of D5, in place of the bounds and the gcd test written there. D3 eliminates x (Res_x(g, ∂g/∂x), roots in the y-coordinate) where Part I eliminates y. D5 searches Poulakis's box (`paramSet`) instead of the box e^Π(s) of Lemma 2.8, and checks every parametrisation found there, not only the first. D6 bounds the values of the pole forms by `D6Data.kBound` (built from `resBound`) and takes residue classes modulo ββ′, in place of R₁, R and M_k. Lean proves the equivalence for these sets; that the sets of Part I, which Part IV counts, give the same answer is the written proof of Part I.
- Computability. The criterion is a noncomputable Lean term: the sets it ranges over (the factorisation over ℚ, roots in ℚ̄, the choice of a parametrisation) are classical constructions, and `decideHasIntZero` is a `Decidable` instance built from them, not an executable program. Their computation within the time bound is Part IV.
- Some lemmas of the paper have no Lean counterpart in the paper's form, because the Lean proof does not need them: Lemma 2.4(i), the equality in Lemma 2.4(ii) (only the inequality used is stated), Lemma 2.5, and the height bound Π(s) of Lemma 2.8 (the Lean criterion searches Poulakis's box directly). Of Lemma B4, the Lean proof states the first assertion of (i) (the right neighbour of a reduced form is reduced; not the bound on λ) and the closure of the computed cycle (within 8D + 8 steps), not the bound 2p ≤ 4D of (ii), nor (iii) or (iv). Of Lemma B3, it states (i)–(iii) and the termination of the iterated reduction ρ*, not the bounds on the number of steps and on the coefficients met.

## Dependency: project-06

The effective Siegel theorem and the function-field library come from project-06 of the Lean development of Alpöge and his collaborator, which is not included here and is not covered by this repository's licence. Our modules import its modules `Statements.EffectiveMordellSharp` (the statement file; definitions `EffectiveMordellSharp.AllDegrees`, `Type'`, `Genus`, `Place` and others), `Statements.EffectiveMordellSharpProvedB` (the proof `w638209.w765667`), and `P.M90260`, `P.M09545`, `P.M03906`, `P.M54283`, `P.M14575` (function fields of curves). The project's statement file agrees with the published statement file `EffectiveMordellSharp.lean` (https://alpo.ge/statements_only.tar.gz) except that the published file ends with the unproved theorem `statement : Statement := sorry`, which the project's copy omits.

To obtain and build it:

1. Download the 14 source tarballs `Arithmetic_part1of14.tar.gz` … `Arithmetic_part14of14.tar.gz` and `tarballs.sha256` from https://math.mit.edu/~drew/alpoge-anon-claude/source/ (the Lean source as checked by A. V. Sutherland, whose verification pages are at https://math.mit.edu/~drew/alpoge-anon-claude/), and check them with `sha256sum -c tarballs.sha256`.
2. Unpack all 14 into one directory; project-06 is `Arithmetic/project-06` (Lean v4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`).
3. In that directory run `lake exe cache get` and `lake build Statements.EffectiveMordellSharpProvedB`. This builds every module of project-06 that this repository imports.
4. Run `./build.sh PATH/TO/Arithmetic/project-06` here.

## Computational checks

`checks/` holds the three scripts the paper cites. The two Python scripts exit with status 0 only if every check passes and every control fails; the Sage script prints a summary table, one line per test case.

- `python3 checks/running-time-explicit-check.py` (standard library only; about one second): 47 checks, namely 41 scalar inequalities of Part IV on a dense grid of s ∈ [3, 10⁸] in floating point and six exact checks at s = 3 (the two decisive inequalities, the absorption step of D4 and the monotonicity of the margins), and five controls that must fail.
- `python3 checks/nonsplit_sanity.py` (standard library only; a few seconds): the procedure of Theorem B in exact integer arithmetic on 400 norm-form instances, 300 general instances and 12 fixed instances with large fundamental units (up to 103 digits), against an independent oracle and brute force, every witness checked by substitution; two controls that must fail.
- `sage checks/genus0_decide.sage` (SageMath with PARI; about seven minutes on one core): 28 test cases (a curve with a parametrisation) across the three sub-cases of step D6, each compared with a brute-force search and marked `agree` (for two of them, 4e and 4f, the point found lies outside the brute-force box), a self-test of the binary quadratic stand-in, and four deliberate controls (C1, C2a, C2b, C3), which must be marked `DISAGREE`. It decides the binary quadratic equations with PARI's `qfbsolve`, not with Theorem B's procedure.

## Versions

- Lean toolchain: `leanprover/lean4:v4.34.1`
- Mathlib: commit `d13f23b723b8a846827a245b89c10fc7d3f11612` (the one project-06 pins)
- project-06: the source tarballs of 12 December 2026 at https://math.mit.edu/~drew/alpoge-anon-claude/source/

## Licence

Apache 2.0; see `LICENSE`. It covers the files of this repository only, not project-06 or Mathlib.
