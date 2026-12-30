module
public import Geometry.PrincipalHomotopyPushout
public import Geometry.CoreMappingTests
public import WeakUnits.SegalStringAttachment

@[expose] public section

/-! # The Segal trivial cofibrations in the two models of the first attachment -/
namespace WeakUnits.Geometry.Sites.Principal
open CategoryTheory Limits
open Theta Theta.Site Theta.Attachment
open Theta.Attachment.Replacements
noncomputable section
variable {C : Theta.Cat} {P : SetPre C} {B : Part P} (S : Stage B)

open Theta.Positive

theorem trivial {R : Support C} (a : S.Proper R) :
    (Mono (transform (includeBar B S.domain)) ∧
      SegalSpace.equivalences R (transform (includeBar B S.domain))) ∧
    (Mono (transform S.inclusion) ∧ SegalSpace.equivalences R (transform S.inclusion)) :=
  ⟨⟨(mono_iff _).mpr (include_mono _ _),
    (SegalSpace.read_test _).mpr fun _ k => Pasting.HEquiv.of_trivial (on_bar a k)⟩,
    ⟨(mono_iff _).mpr (previous_mono _ _),
      (SegalSpace.read_test _).mpr fun _ k => Pasting.HEquiv.of_trivial (on_relative a k)⟩⟩

theorem intermediate :
    IsPushout (transform (includeBar B S.domain)) (transform (attachBar B S.domain))
      (transform (assemble B S.domain)) (transform S.inclusion) :=
  pushout_of_read (Replacements.pushout B S.domain)

theorem tensor :
    IsPushout (transform (S.sphere.embed.const.tensor (Bar.nerve S.punctured)))
      (transform (BoundaryTensor.first S.sphere.asPre (Bar.nerve S.punctured)))
      (transform (BoundaryTensor.variablePart S.sphere (Bar.nerve S.punctured)))
      (transform S.ends) :=
  pushout_of_read (BoundaryTensor.pushout _ _)

end
end WeakUnits.Geometry.Sites.Principal
