/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5

/-! Kernel axioms of the declarations that carry the paper's results.
Run by `./build.sh` after the library is built. -/

-- Theorem A, correctness of the criterion, with (H1) and (B1)–(B4) discharged
#print axioms Smale5.smale5_closed
#print axioms Smale5.smale5_fin_closed
#print axioms Smale5.smale5_dec_closed

-- Theorem A with (H1) and (B1)–(B4) as explicit hypotheses
#print axioms Smale5.smale5
#print axioms Smale5.smale5_fin
#print axioms Smale5.smale5_dec
#print axioms Smale5.decideHasIntZero
#print axioms Smale5.smale5_search_bounds
#print axioms Smale5.criterion_of_zero

-- (H1): the effective Siegel theorem, proved in project-06
#print axioms w638209.w765667

-- (B1)–(B4): the four function-field facts
#print axioms Smale5.riemannGenus_proof
#print axioms Smale5.polesArePlaces_proof
#print axioms Smale5.liftNonsingular_proof
#print axioms Smale5.nonsingularAbsIrred_proof

-- Part I: lemmas and steps of algorithm D
#print axioms Smale5.singRes_ne_zero
#print axioms Smale5.point_of_intValues
#print axioms Smale5.natAbs_hev_le_resBound
#print axioms Smale5.exists_valid_of_poleCount
#print axioms Smale5.exists_mem_paramSet
#print axioms Smale5.siegel_box
#print axioms Smale5.D6Data.intValues_of_check
#print axioms Smale5.D6Data.check_of_coprime

-- Theorem B and Lemmas B1–B5
#print axioms Smale5.Gauss.dec_correct
#print axioms Smale5.Gauss.lemmaB1
#print axioms Smale5.Gauss.lemmaB2
#print axioms Smale5.Gauss.rho_c_lt
#print axioms Smale5.Gauss.rho_B3i
#print axioms Smale5.Gauss.rho_B3ii
#print axioms Smale5.Gauss.reduced_of_win
#print axioms Smale5.Gauss.R_reduced
#print axioms Smale5.Gauss.cycle_closes
#print axioms Smale5.Gauss.lemmaB5
