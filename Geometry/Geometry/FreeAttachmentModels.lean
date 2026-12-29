module
public import Geometry.PastingModelCategory

@[expose] public section

/-! # Trivial cofibrations for arbitrary choices of free skeleton and pushout -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace FreeAttachment
variable {n : ℕ} {U V : Full (theta n)}

open Theta.NerveStep PastingStep
variable {I : Type} {A B : SetPre (theta n)} {z y : (theta n).Obj}
    {faces : GlobeFaces (Support.thetaSystem n) y z} {a : I → Bool → A.obj y}

theorem in_models (h : Universal faces a)
    {v : NatMap (walls I z) A} (k : HasFaces faces a v)
    {l : NatMap A B} {t : I → B.obj z} (w : GlobularTest.Free faces l t a)
    {i : simplicial A.const ⟶ U} {j : globes I z ⟶ U}
    (p : IsPushout (boundaries v) (rimsMap I z) i j)
    (f : U ⟶ simplicial B.const) (e : i ≫ f = old l) (b : j ≫ f = labels t) :
    LocalCofibration f ∧ ∀ T : Full (theta n), Right.segal (Inert.outer T) →
      Small.Trivial (pre f (Inert.replace T)) ∧ Inert.Extends f (Inert.replace T) :=
  ⟨((h.2.2 v k l t w).arbitrary p f e b).local_cofibration,
    (Inert.attachment h k w p f e b).2⟩

end FreeAttachment
end
end WeakUnits.Geometry.Sites
