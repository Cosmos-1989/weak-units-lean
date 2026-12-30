module
public import Geometry.PurePrincipalSquare
public import Geometry.PushoutPresheaves
public import WeakUnits.PairPathObstruction

@[expose] public section

/-! # The ordinary attachment and the relative homotopy pushout inside the colimit pair -/
namespace WeakUnits.Geometry.Sites.Principal
open CategoryTheory Limits
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Attachment
open Theta.Positive.PureSite.Term
noncomputable section
variable {n : ℕ} {P : SetPre (siteCat n)} {p : Cell P} (A : Step p)

theorem ambient :
    IsPushout (transform A.boundaryPart.embed.const)
      (transform (LocalPair.wall A.smaller).const) (transform (LocalPair.evaluate A.smaller).const)
      (transform A.smaller.embed.const) :=
  pushout_of_read (LocalPair.pushout A.smaller)

theorem local_square :
    (Mono (transform A.localStage.inclusion) ∧
      SegalSpace.equivalences (system n) (transform A.localStage.inclusion)) ∧
    Cobase.Derived (transform A.localStage.upper) (transform A.localStage.forget)
      (transform (augmentation A.localStage)) (transform (Theta.Site.yoneda A.collected A.tip).const) ∧
    transform A.localStage.ends ≫ transform A.localStage.upper =
      transform A.localStage.wall.const ≫ transform A.localStage.inclusion ∧
    transform A.localStage.inclusion ≫ transform (augmentation A.localStage) =
      transform A.boundaryPart.embed.const :=
  ⟨(trivial _ A.local_proper).2,homotopy_pushout _,relative _⟩

end
end WeakUnits.Geometry.Sites.Principal
