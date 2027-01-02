module
public import Geometry.DiagramCriterionApplications
public import Geometry.WreathResolutionTheorem
public import Geometry.DefinitionSevenCylinder

@[expose] public section

/-! # The section on Definition 7.1 and the strict comparison of diagrams

Use the prescribed realization on the recursive source. The comparison
of a diagram with the realization of its representatives is the pullback
of one span on the entire target, even when the indexing category has
distinguished arrows of its own.
-/
namespace WeakUnits.Geometry.Localization.RecursiveSource
open CategoryTheory Categories
open Ordinary (Relative RelFun DiagramInverses Change Zigzag DiagramSpan)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open scoped WeakUnits.Geometry.Localization.Wreath
open Sites (thetaModels)
open Wreath.Resolution (Family theta_families)
open Cells.DefinitionSeven (source refinement)
open WeakUnits.Geometry.Localization.RecursiveSource.Positive (markedNerve strict_agreement realizedNerve)
noncomputable section

/-- Restrict a transformation whose original index need not be small. -/
def restrictChange {I : Relative.{0,0}} {J K : Relative.{1,0}}
    {F G : RelFun J K} (p : Change F G) (X : RelFun I J) :
    Change (X.follow F) (X.follow G) where
  val x := p.val (X.obj x)
  weak x := p.weak (X.obj x)
  natural f := p.natural (X.map f)

theorem diagrams_for_send : DiagramInverses send back :=
  Cells.DefinitionSeven.diagrams.comp
    (Cells.Algebraic.theta_diagrams.comp (Sites.theta_description 4).diagrams_inverse)

/-- The two legs are trivial fibrations at every shape. Their realizations
admit fibrewise contractions after arbitrary topological base change. -/
theorem lemma_13_1 :
    ∃ (H : RelFun (thetaModels 4) (thetaModels 4))
      (p : Change H (back.follow send)) (q : Change H (.identity _)),
      Family p ∧ Family q ∧
      ∀ (I : Relative.{0,0}) (X : RelFun I (thetaModels 4)),
        Family (restrictChange p X) ∧ Family (restrictChange q X) := by
  obtain ⟨H,p,q,a,b⟩ := (theta_families _ _).mp (Zigzag.rev diagrams_for_send.2)
  exact ⟨H,p,q,a,b,fun _ X => ⟨fun i => a (X.obj i),fun i => b (X.obj i)⟩⟩

variable {I : Relative.{0,0}}

/-- A given strict diagram represents X exactly when it and the chosen
representatives admit a common strict diagram with two natural DK maps.
The comparison in the presheaves can be required to use trivial fibrations. -/
theorem represents_diagram (X : RelFun I (thetaModels 4)) (A : RelFun I source) :
    (∃ (H : RelFun I (thetaModels 4)) (p : Change H X) (q : Change H (A.follow send)),
      Family p ∧ Family q) ↔ DiagramSpan A (X.follow back) :=
  (theta_families _ _).symm.trans ((refinement.represent diagrams_for_send X).2 A)

/-- Both directions of the diagram comparison for the actual functor
used in the full image theorem. No marked diagram on the target is given. -/
theorem strict_iff_resolved (A B : RelFun I source) :
    DiagramSpan A B ↔ ∃ (H : RelFun I (thetaModels 4))
      (p : Change H (A.follow send)) (q : Change H (B.follow send)), Family p ∧ Family q :=
  (refinement.through diagrams_for_send).trans (theta_families _ _)

/-- The prescribed marked realization induces the equivalence for every
choice of localization maps. Each strict diagram admits a return span. -/
theorem prescribed_comparison :
    markedNerve ⋙ Sites.MarkedCompletion.prescribedFunctor 4 = realizedNerve ∧
    DiagramCriterion.Compares send back ∧
    FullPresentation ambient (thetaCondition 4) ∧
    ∀ {J : Relative.{0,0}} (A : RelFun J source),
      DiagramSpan A ((A.follow send).follow back) :=
  ⟨strict_agreement, DiagramCriterion.theorem_1_2.2, image.presentation,
    fun A => refinement.round_trip diagrams_for_send A⟩

end
end WeakUnits.Geometry.Localization.RecursiveSource
