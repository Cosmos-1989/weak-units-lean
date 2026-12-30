module
public import Geometry.PresentationPairTheorem
public import Geometry.WeightedPushouts

@[expose] public section

/-! # Weight stages and their colimit with all ordinary presentation pairs specified -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open FullComparison (asFunctor)
variable {n : ℕ} {N : SetPre (theta n)} {A : Part N}
    (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
open FamilyAttachment
variable (k : Dimension.Effective N)

structure Filtration (W : Weights A) (k : Dimension.Effective N) : Prop where
  pair : ∀ {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
    {I : Type} [SmallCategory I] (E : IsoCat I (Labelled N r)), Result W a k E
  stages : ∀ w,
    IsPushout (coproduct (rimCells W w)) (gluing (W.attachments w))
      (cellMap (W.attachments w)) (inc W w) ∧
    Cobase.Derived (coproduct (rimCells W w)) (gluing (W.attachments w))
      (cellMap (W.attachments w)) (inc W w)
  cofibrations : ∀ w, Mono (inc W w) ∧
    SegalSpace.equivalences (Support.thetaSystem n) (inc W w)
  start : lower W ⟨0,0,0⟩ = A
  all : ∀ {x} (s : N.obj x), ∃ w, (lower W w).has s
  comparison : Mono (transform A.embed.const) ∧
    SegalSpace.equivalences (Support.thetaSystem n) (transform A.embed.const)

theorem exhaustive {x} (s : N.obj x) : ∃ w, (lower W w).has s := by
  let w := W.count (Theta.total (X := N) s)
  exact ⟨w.succ,.inr (Weight.before_succ.mpr (.inr rfl))⟩

theorem filtration (m : Erasure.Suitable A) : Filtration W k :=
  ⟨by intro r a I inst E; exact result W a k E m,at_weight W,step W m,W.principal.grading.start,
    fun s => exhaustive W s,exhaust W m⟩

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted
