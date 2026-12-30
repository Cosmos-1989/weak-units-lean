module
public import Geometry.RelabelledPair
public import Geometry.WeightedComplement
public import Geometry.MonicCobaseSquare

@[expose] public section

/-! # Ordinary colimits, complements and the Segal test in any fixed coordinates -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open FullComparison (asFunctor)
variable {n : ℕ} {N : SetPre (theta n)} {A : Part N}
    (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
variable (k : Dimension.Effective N) {I : Type} [SmallCategory I]
    (E : IsoCat I (Labelled N r))

structure Result (W : Weights A) (a : ¬ A.has r) (k : Dimension.Effective N)
    {I : Type} [SmallCategory I] (E : IsoCat I (Labelled N r)) : Prop where
  final : (includeLabel W a).Final
  all : Nonempty (IsColimit (whole W a E))
  proper : Nonempty (IsColimit (part W a E))
  legs : ∀ i, (inclusion W a E).app i =
    (ProperFaces.J (Support.thetaSystem n) ((domains E).obj i)).ι
  comparison : arrow W a k E = write (W.L r).embed
  mono : Mono (arrow W a k E)
  outside : ∀ x, Nonempty ({t : (W.M r).obj x // ¬ (W.L r).has t} ≃
    {s : N.obj x // total (X := N) s = r})
  trivial : Mono (transform (W.L r).embed.const) ∧
    SegalSpace.equivalences (Support.thetaSystem n) (transform (W.L r).embed.const)
  attach : IsPushout (transform (W.L r).embed.const)
    (transform (LocalPair.wall (W.earlier r)).const)
    (transform (LocalPair.evaluate (W.earlier r)).const) (transform (W.earlier r).embed.const)
  derived : Cobase.Derived (transform (W.L r).embed.const)
    (transform (LocalPair.wall (W.earlier r)).const)
    (transform (LocalPair.evaluate (W.earlier r)).const) (transform (W.earlier r).embed.const)

theorem result (m : Erasure.Suitable A) : Result W a k E :=
  ⟨final W a k,⟨whole_colimit W a k E⟩,⟨part_colimit W a k E⟩,inclusion_app W a E,
    arrow_eq W a k E,mono_arrow W a k E,fun x => ⟨complement W a x⟩,
    trivial W a m,attached W r,Cobase.derived_of_mono (attached W r) (trivial W a m).1⟩

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted
