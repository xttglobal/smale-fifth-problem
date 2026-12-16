/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Main
import Smale5.FunctionFieldGenus
import Smale5.FunctionFieldPoles
import Smale5.FunctionFieldLift
import Smale5.AbsIrredDescent
import Statements.EffectiveMordellSharpProvedB

/-!
# Theorem A with (H1) and (B1)–(B4) discharged

(H1) is `w638209.w765667 : EffectiveMordellSharp.AllDegrees` (Alpöge and collaborator, project-06,
`Statements.EffectiveMordellSharpProvedB`); (B1)–(B4) are `Smale5.riemannGenus_proof`,
`Smale5.polesArePlaces_proof`, `Smale5.liftNonsingular_proof`, `Smale5.nonsingularAbsIrred_proof`.
What remains as hypotheses: (H2) `Poulakis`, and for the decided form Gauss's theorem (G).
-/

namespace Smale5

theorem smale5_closed (H2 : Poulakis) (f : MvPolynomial (Fin 2) ℤ) :
    HasIntZero f ↔ f = 0 ∨ ∃ g ∈ factorSet f, Criterion g :=
  smale5 w638209.w765667 H2 riemannGenus_proof polesArePlaces_proof liftNonsingular_proof
    nonsingularAbsIrred_proof f

theorem smale5_fin_closed (H2 : Poulakis) (f : MvPolynomial (Fin 2) ℤ) :
    HasIntZero f ↔ f.support = ∅ ∨ ∃ g ∈ factorSet f, CriterionFin g :=
  smale5_fin w638209.w765667 H2 riemannGenus_proof polesArePlaces_proof liftNonsingular_proof
    nonsingularAbsIrred_proof f

theorem smale5_dec_closed (H2 : Poulakis) (HG : Gauss.GaussCycle) (f : MvPolynomial (Fin 2) ℤ) :
    HasIntZero f ↔ f.support = ∅ ∨ ∃ g ∈ factorSet f, CriterionDec g :=
  smale5_dec w638209.w765667 H2 HG riemannGenus_proof polesArePlaces_proof liftNonsingular_proof
    nonsingularAbsIrred_proof f

end Smale5
