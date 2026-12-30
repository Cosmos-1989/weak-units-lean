module
public import Geometry.WeightedComplement
public import Geometry.StandardFamilySquare
public import WeakUnits.LocalWeightStep

@[expose] public section

/-! # The exact ordinary pairs at each weight and the resulting Segal equivalence -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment Theta.Collapse
open FullComparison (asFunctor)
variable {n : ℕ} {N : SetPre (theta n)} {A : Part N}
    (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
open FamilyAttachment

abbrev lower (w : Weight) := W.principal.grading.before w
abbrev inc (w : Weight) := transform (W.attachments w).advance.const
abbrev rimCells (w : Weight) (i : W.New w) := W.L i.val.val

theorem at_weight (w : Weight) :
    IsPushout (coproduct (rimCells W w)) (gluing (W.attachments w))
      (cellMap (W.attachments w)) (inc W w) ∧
    Cobase.Derived (coproduct (rimCells W w)) (gluing (W.attachments w))
      (cellMap (W.attachments w)) (inc W w) :=
  ⟨standard _,computes _⟩

theorem step (m : Erasure.Suitable A) (w : Weight) :
    Mono (inc W w) ∧ SegalSpace.equivalences (Support.thetaSystem n) (inc W w) := by
  refine ⟨Cobase.monic_change (at_weight W w).1 (standard_mono _),?_⟩
  exact (SegalSpace.read_test _).mpr (fun _ k =>
    Pasting.HEquiv.of_trivial ((Theta.Positive.Entire.Core.restrict_iff _).mpr
      (W.simultaneous m w k)))

include W in
theorem exhaust (m : Erasure.Suitable A) :
    Mono (transform A.embed.const) ∧
    SegalSpace.equivalences (Support.thetaSystem n) (transform A.embed.const) :=
  ⟨(mono_iff _).mpr fun _ _ _ _ h => Subtype.ext h,
    (SegalSpace.read_test _).mpr (fun T k =>
      Pasting.HEquiv.of_trivial ((Theta.Positive.Entire.Segal.on_part _ T).mpr
        (W.by_local_pairs m k)))⟩

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted
