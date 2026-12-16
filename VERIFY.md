# Verification record

Checked on 16 December 2026 from a copy of this repository with no build output, with Lean 4.34.1, against a built copy of project-06 (Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) obtained as described in `README.md` (the 14 source tarballs checked against `tarballs.sha256`, then `lake exe cache get` and `lake build Statements.EffectiveMordellSharpProvedB` in project-06).

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, `build.sh` and `lean-toolchain`: `761af96429c26947e1e0fad336b42a60c10a330e025c790f2f8de18d3b6c7ec2`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'build.sh' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The library has 16 modules and 5,448 lines: the root file `Smale5.lean`, which imports `Smale5.Closed`, and the 15 modules of its import closure in `Smale5/`. Its only other imports are Mathlib and seven modules of project-06 (listed in `README.md`); no file of project-06 is included. Every check below was run on exactly these sources.

## Build

The repository is built without Lake, by `./build.sh PATH/TO/project-06`: each module is compiled by `lean -o` in dependency order with `LEAN_PATH` pointing at the build directories of project-06 and its packages, which are only read. This is the only build method that was tested; no lakefile is provided, because declaring project-06 as a Lake dependency could make Lake rebuild or rewrite that development, and that route was not tried.

`./build.sh` compiled all 16 modules with no errors in 798 s, and the whole script, including `Axioms.lean`, ran in 15 min 26 s wall (one core and a 6 GiB memory cap, on a shared machine with other jobs running; in an earlier run with a 4 GiB cap the first two modules compiled three to four times more slowly). Lean printed 57 linter and deprecation warnings, for example `if_pos` deprecated in favour of `ite_eq_left`, and no errors.

## Axioms

`build.sh` then elaborated `Axioms.lean` and checked its output: all 32 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`. `#print axioms` follows the whole dependency closure, so this covers the proof `w638209.w765667` of the effective Siegel theorem in project-06 as well.

```
'Smale5.smale5_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.smale5_fin_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.smale5_dec_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.smale5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.smale5_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.smale5_dec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.decideHasIntZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.smale5_search_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.criterion_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'w638209.w765667' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.riemannGenus_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.polesArePlaces_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.liftNonsingular_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.nonsingularAbsIrred_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.singRes_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.point_of_intValues' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.natAbs_hev_le_resBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.exists_valid_of_poleCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.exists_mem_paramSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.siegel_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.D6Data.intValues_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.D6Data.check_of_coprime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.Gauss.dec_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.Gauss.lemmaB1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.Gauss.lemmaB2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.Gauss.rho_c_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.Gauss.rho_B3i' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.Gauss.rho_B3ii' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.Gauss.reduced_of_win' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.Gauss.R_reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.Gauss.cycle_closes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale5.Gauss.lemmaB5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Control: in the same environment, right after the build, a file outside the repository that imports `Smale5.Defs` and proves `Smale5.NonsingularAbsIrred` by `sorry` makes `#print axioms` print `[propext, sorryAx, Classical.choice, Quot.sound]`, as it should. The control file is not part of this repository.

## Partial kernel replay

`leanchecker -v M` (Lean 4.34.1), run once for each module `M` with the `LEAN_PATH` of `build.sh`, replayed the declarations of 14 of the 16 modules in the Lean kernel, each with exit code 0: `Smale5.Defs`, `Forms`, `GaussNonsplit`, `Box`, `Siegel`, `Singular`, `D6`, `Poles`, `Param`, `Main`, `FunctionFieldGenus`, `FunctionFieldPoles`, `AbsIrredDescent` and `FunctionFieldLift` (147 s in total, one core, at most 6.0 GiB of memory each). These contain every declaration of the library except the three theorems of `Smale5.Closed`, which apply `smale5`, `smale5_fin` and `smale5_dec` to the proofs of (H1) and (B1)–(B4), and the root `Smale5`, which declares nothing.

`Smale5.Closed` and `Smale5` were not replayed: their imports contain the whole proof `w638209.w765667` in project-06, and loading that environment for the replay needs more than 32 GiB of memory (an attempt on this machine was stopped at that limit). They were checked by the kernel when they were compiled. project-06 itself was not replayed here; it is taken as built, and its own kernel check is recorded by its distributors.

## Source scan

The `.lean` sources contain no `sorry`, `admit`, `axiom` declaration, `opaque`, `unsafe`, `implemented_by`, `@[extern]`, `native_decide`, `Lean.ofReduceBool` or `set_option`, and no `#eval` or `#check`. The only `#print` commands are those in `Axioms.lean`.

## Computational checks

On 16 December 2026, `python3 checks/running-time-explicit-check.py` (Python 3.14) reported 47 checks passed, all five controls failed as they must, `ALL OK`, exit status 0, in about one second. `python3 checks/nonsplit_sanity.py` reported 400 norm-form and 300 general instances with no disagreement, the two controls failing as they must, 12 fixed instances with no disagreement, `ALL OK`, exit status 0, in 4 s. On 15 December 2026, `sage checks/genus0_decide.sage` (one core, 7 min) gave a summary table identical, line for line, to the one recorded when the paper was released: 28 test cases marked `agree`, the self-test of the binary quadratic stand-in marked `agree`, and the four controls C1, C2a, C2b and C3 marked `DISAGREE`, as they must be.
