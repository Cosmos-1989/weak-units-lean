module
public import Geometry.PairLiftCriterion

@[expose] public section

/-! # The local square with the canonical arrow between both ordinary colimits -/
namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Pasting (Contraction KanObject HEquiv)
open Pasting.Fillers (Acyclic finish terminate basepoint)
open Pasting.Arc (atEnd)

namespace LocalExtension
open Theta.Positive.PureSite.Term
variable {n r : ℕ} {P : SetPre (siteCat n)}
    {p : Cell P} {A : Step p} {Y : Pre (siteCat n)}
    {e : Fin 2 → (Theta.Site.space (full A.collected) Y).obj 0}
    {g : (Theta.Site.space A.boundaryPart Y).obj 1}
    {h : ∀ j, (select Y (top A.boundaryPart)).app (e j) = atEnd g j}
open RelativePaths
open Bar.Diagram.Base
open Sites Sites.PresentationColimits CategoryTheory.Limits

structure Square (A : Step p) : Prop where
  total : Nonempty (IsColimit (termCocone A))
  proper : Nonempty (IsColimit (termBoundary A))
  inclusions : ∀ i : OverTerm p,
    (termInclusion A).app i = (ProperFaces.J (system n) i.val.src).ι
  comparison : pairMap A = write A.boundaryPart.embed
  monic : Mono (pairMap A)
  attach : IsPushout (transform A.boundaryPart.embed.const)
    (transform (Attachment.LocalPair.wall A.smaller).const)
    (transform (Attachment.LocalPair.evaluate A.smaller).const) (transform A.smaller.embed.const)
  boundary : A.localStage.sphere = (bound n).sk (peak n)
  first : Mono (transform A.localStage.inclusion) ∧
    SegalSpace.equivalences (system n) (transform A.localStage.inclusion)
  derived : Cobase.Derived (transform A.localStage.upper) (transform A.localStage.forget)
    (transform (Principal.augmentation A.localStage)) (transform (Theta.Site.yoneda A.collected A.tip).const)
  wall : transform A.localStage.ends ≫ transform A.localStage.upper =
    transform A.localStage.wall.const ≫ transform A.localStage.inclusion
  base : transform A.localStage.inclusion ≫ transform (Principal.augmentation A.localStage) =
    transform A.boundaryPart.embed.const

theorem square (A : Step p) : Square A := by
  obtain ⟨m,d,w,b⟩ := Principal.local_square A
  exact ⟨⟨termColimit A⟩,⟨termBoundaryColimit A⟩,inclusion_app A,induced_map A,
    mono_pair A,Principal.ambient A,A.local_boundary,m,d,w,b⟩

end LocalExtension
end
end WeakUnits.Geometry
