module
public import Geometry.InertPastingFamilies
public import Geometry.InertBinaryTheorem
public import Geometry.FreeTowerPushouts

@[expose] public section

/-! # Testing the universal free attachments of Theorem 1.3 on all derived Segal diagrams -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Inert
variable {C : Theta.Cat} {W : Wide C} {d : ℕ}
open Pasting (KanObject HEquiv)
open Presented
variable {U V T : Full (theta d)}

open Limits Theta.NerveStep FreeAttachment

variable {I : Type} {A B : SetPre (theta d)} {z y : (theta d).Obj}
    {faces : GlobeFaces (Support.thetaSystem d) y z} {a : I → Bool → A.obj y}

/-- Each field of `FreeAttachment.theorem_1_3` supplies this hypothesis
at one of the three stages of a free tower. -/
theorem attachment (h : Universal faces a)
    {v : NatMap (walls I z) A} (k : HasFaces faces a v)
    {l : NatMap A B} {t : I → B.obj z} (w : GlobularTest.Free faces l t a)
    {i : simplicial A.const ⟶ U} {j : globes I z ⟶ U}
    (p : IsPushout (boundaries v) (rimsMap I z) i j)
    (f : U ⟶ simplicial B.const) (e : i ≫ f = old l) (b : j ≫ f = labels t) :
    Mono f ∧ ∀ T : Full (theta d), Right.segal (outer T) →
      Small.Trivial (pre f (replace T)) ∧ Extends f (replace T) :=
  let c := (h.2.2 v k l t w).arbitrary p f e b
  ⟨c.mono,fun _ => derived c⟩

end Inert
end
end WeakUnits.Geometry.Sites
