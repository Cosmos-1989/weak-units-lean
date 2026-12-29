module
public import Geometry.EvaluationCofibration

@[expose] public section

/-! # Right properness of the injective model and evaluation of localized fibrations -/
namespace WeakUnits.Geometry.Sites.Evaluation
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Presented (fibrantDiagrams)
noncomputable section
local instance modelForInjectiveRightProper : ModelCategory SSet.{0} := KanQuillen.model
variable {I : Theta.Cat} {A B E D : Full I} {X Y : SSet.{0}}

theorem evaluated (P : Presented I) (p : E ⟶ B) (a : (Shape I)ᵒᵖ) :
    letI := Recognition.model P
    Fibration p → Fibration (p.app a) := by
  let := Recognition.model P
  intro h
  apply (KanQuillen.acyclic_lifting _).mpr
  intro X Y i e
  apply ((evaluationAdjunctionRight SSet.{0} a).hasLiftingProperty_iff i p).mp
  exact (Recognition.fibration P p).mp h _
    ⟨mono a i e.1,P.inverts_pointwise _ (trivial a i e)⟩

theorem trivial_evaluated (P : Presented I) (p : E ⟶ B) (a : (Shape I)ᵒᵖ) :
    letI := Recognition.model P
    Fibration p → WeakEquivalence p → Fibration (p.app a) ∧ WeakEquivalence (p.app a) := by
  let := Recognition.model P
  intro h l
  apply (KanQuillen.acyclic_fibration_iff _).mpr
  intro X Y i e
  apply ((evaluationAdjunctionRight SSet.{0} a).hasLiftingProperty_iff i p).mp
  have m := (Recognition.left P _).mpr (mono a i e)
  infer_instance

variable {i : A ⟶ B} {p : E ⟶ B} {f : D ⟶ A} {g : D ⟶ E} (w : IsPullback f g i p)

include w in
theorem along (P : Presented I) :
    letI := Recognition.model P
    Fibration p → pointwise I i → pointwise I g := by
  let := Recognition.model P
  intro k h a
  exact KanQuillen.pullback_weak (h a) (evaluated P p a k) (w.app a)

include w in
theorem injective :
    letI := Recognition.model (fibrantDiagrams I)
    Fibration p → WeakEquivalence i → WeakEquivalence g := by
  let := Recognition.model (fibrantDiagrams I)
  intro k h
  have d (u : A ⟶ B) := (Recognition.equivalences (fibrantDiagrams I) u).trans
    (Presented.basic_iff u)
  exact (Recognition.equivalences _ _).mpr ((Presented.basic_iff _).mpr
    (along w (fibrantDiagrams I) k ((d i).mp h)))

end
end WeakUnits.Geometry.Sites.Evaluation
