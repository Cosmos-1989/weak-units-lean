module
public import Geometry.PastingContinuousLifts
public import Geometry.FreeAttachmentModels

@[expose] public section

/-! # The family lifting test for any solution of the free attachment problem -/
namespace WeakUnits.Geometry.Sites.FreeAttachment
open CategoryTheory Opposite Limits
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive Theta.NerveStep PastingStep
universe u
variable {n : ℕ} {U : Full (theta n)}
variable {I : Type} {A B : SetPre (theta n)} {z y : (theta n).Obj}
    {faces : GlobeFaces (Support.thetaSystem n) y z} {a : I → Bool → A.obj y}

theorem families (h : Universal faces a)
    {v : NatMap (walls I z) A} (k : HasFaces faces a v)
    {l : NatMap A B} {t : I → B.obj z} (w : GlobularTest.Free faces l t a)
    {i : simplicial A.const ⟶ U} {j : globes I z ⟶ U}
    (p : IsPushout (boundaries v) (rimsMap I z) i j)
    (f : U ⟶ simplicial B.const) (e : i ≫ f = old l) (b : j ≫ f = labels t) :
    Families.{u} f ∧ ∀ T : Full (theta n), Right.segal (Inert.outer T) →
      KanQuillen.LiftTest.{u} (pre f (Inert.replace T)) :=
  ⟨(in_models h k w p f e b).1.families,fun T c =>
    KanQuillen.lift_test _ ((in_models h k w p f e b).2 T c).1⟩

end
end WeakUnits.Geometry.Sites.FreeAttachment
