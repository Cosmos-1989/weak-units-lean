module
public import Geometry.PuncturedIndex

@[expose] public section

/-! # Both colimits and the derived square of a single nongenerating arrow -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open FullComparison (asFunctor)
variable {n : ℕ} {N : SetPre (theta n)} {A : Part N}
    (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
variable (k : Dimension.Effective N) {I : Type} [SmallCategory I]
    (E : IsoCat I (Labelled N r)) (U : ObjectProperty I)
    (e : ∀ i, U i ↔ (E.functor.obj i).data.Proper) (s : Erasure.Suitable A)

structure PairSquare (W : Weights A) (a : ¬ A.has r) (k : Dimension.Effective N)
    {I : Type} [SmallCategory I] (E : IsoCat I (Labelled N r)) (U : ObjectProperty I)
    (s : Erasure.Suitable A) : Prop extends Result W a k E where
  selects : ∀ i, U i ↔ (E.functor.obj i).data.Proper
  chains : Nonempty (diagram (Join.Nerves.simp (Fibre.proper N r)) ≅
    CategoryTheory.nerve U.FullSubcategory)
  comparison_total : ∀ i : U.FullSubcategory,
    write ((W.punctured a s).chart (atPoint E U selects i)) = (whole W a E).ι.app i.obj
  comparison_part : ∀ i : U.FullSubcategory,
    (part W a E).ι.app i.obj ≫ write (W.L r).embed =
    (inclusion W a E).app i.obj ≫ write ((W.punctured a s).chart (atPoint E U selects i))
  square : Cobase.Derived (transform ((W.punctured a s).includeBar (thetaClosed n)))
    (transform ((W.punctured a s).attachBar (thetaClosed n)))
    (transform ((W.punctured a s).evaluate (thetaClosed n))) (transform (W.L r).embed.const)
  upper : Mono (transform ((W.punctured a s).includeBar (thetaClosed n))) ∧
    SegalSpace.equivalences (Support.thetaSystem n)
      (transform ((W.punctured a s).includeBar (thetaClosed n)))

include e in
theorem pair_square : PairSquare W a k E U s where
  toResult := { result W a k E s with
    trivial := Punctured.lower (W.punctured a s) (thetaClosed n) (s.conical ⟨r,a⟩) }
  selects := e
  chains := ⟨strings a E U e s⟩
  comparison_total := leg_at W a E U e s
  comparison_part := boundary_at W a E U e s
  square := Punctured.homotopy_pushout (W.punctured a s) (thetaClosed n) (s.conical ⟨r,a⟩)
  upper := Punctured.upper _ _

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted
