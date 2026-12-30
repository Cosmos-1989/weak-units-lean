module
public import Geometry.PastedDerivedSquare
public import WeakUnits.PrincipalPushoutSquare

@[expose] public section

/-! # The homotopy pushout of the principal globe relative to the earlier filtration -/
namespace WeakUnits.Geometry.Sites.Principal
open CategoryTheory Limits
open Theta Theta.Site Theta.Attachment
open Theta.Attachment.Replacements
noncomputable section
variable {C : Theta.Cat} {P : SetPre C} {B : Part P} (S : Stage B)

theorem strict_model : Cobase.Derived (transform S.upper) (transform S.forget)
    (transform (simplify S.old)) (transform S.globeIn) := by
  have h := pushout_of_read (a := transform S.ends) (b := transform S.wall.const)
    (c := transform S.tubeMap) (d := transform (includePrevious S.old)) S.tube_pushout
  have k := pushout_of_read (a := transform S.ends ≫ transform S.forget)
    (b := transform S.wall.const) (c := transform S.land.const)
    (d := transform S.oldMap.const) S.globe_pushout
  have g := pushout_of_read (a := transform (intoPartial B S.domain))
    (b := transform (collapse B S.domain)) (c := transform (simplify S.old))
    (d := transform (constantPart S.domain)) (principal_pushout S.old)
  exact Cobase.derived_paste (t := transform (collapse B S.domain)) h k (read_injective S.tube_commutes)
    (read_injective S.old_commutes) ((mono_iff _).mpr S.ends_mono)
    ((mono_iff _).mpr S.wall_mono) g ((mono_iff _).mpr (intoPartial_mono _ _))

abbrev augmentation := (simplify S.old).thenMap (Theta.Attachment.project S.domain)

theorem weak : pointwise C (transform (Theta.Attachment.project S.domain)) :=
  (pointwise_iff _).mpr fun t => (Pasting.weakMap_iff _).mpr
    (Pasting.KanTest.of_equiv (project_equiv S.domain t))

theorem homotopy_pushout :
    Cobase.Derived (transform S.upper) (transform S.forget)
      (transform (augmentation S)) (transform (Theta.Site.yoneda P S.globe.label).const) :=
  (strict_model S).augment (weak S)

theorem relative :
    transform S.ends ≫ transform S.upper = transform S.wall.const ≫ transform S.inclusion ∧
    transform S.inclusion ≫ transform (augmentation S) = transform B.embed.const :=
  ⟨read_injective S.under_wall,read_injective S.project_previous⟩

end
end WeakUnits.Geometry.Sites.Principal
