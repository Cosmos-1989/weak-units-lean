module
public import Geometry.FamilyAttachmentSquare

@[expose] public section

/-! # The usual coproduct maps and the derived pushout at one weight -/
namespace WeakUnits.Geometry.Sites.FamilyAttachment
open CategoryTheory Limits
noncomputable section
open Theta Theta.Site Site.Attachment
open MarkedCompletion.Explicit
variable {C : Theta.Cat} {X : SetPre C} {A B : Part X} {I : Type}
    {Y : I → SetPre C} {U : ∀ i, Part (Y i)} (D : Site.Attachment A B Y U)

abbrev domains (U : ∀ i, Part (Y i)) := terms (Site.Attachment.rims U)
abbrev codomains (Y : I → SetPre C) := terms (Site.Attachment.spaces Y)
abbrev first (U : ∀ i, Part (Y i)) := sumIso (Site.Attachment.rims U)
abbrev second (Y : I → SetPre C) := sumIso (Site.Attachment.spaces Y)

def gluing : ∐ domains U ⟶ simplicial A.asPre.const := (first U).inv ≫ transform D.walls
def cellMap : ∐ codomains Y ⟶ simplicial B.asPre.const := (second Y).inv ≫ transform D.fill

theorem face (i : I) :
    Sigma.ι (domains U) i ≫ gluing D = transform (D.onBoundary i).const := by
  rw [← sum_injection,gluing,Category.assoc,first,Iso.hom_inv_id_assoc]
  rfl

theorem cell (i : I) :
    Sigma.ι (codomains Y) i ≫ cellMap D = transform (D.onCell i).const := by
  rw [← sum_injection,cellMap,Category.assoc,second,Iso.hom_inv_id_assoc]
  rfl

theorem standard : IsPushout (coproduct U) (gluing D) (cellMap D) (transform D.advance.const) := by
  refine (ordinary D).of_iso (first U) (second Y) (Iso.refl _) (Iso.refl _)
    (arrow_eq U) ?_ ?_ ?_
  · rw [Iso.refl_hom,Category.comp_id,gluing,Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom,Category.comp_id,cellMap,Iso.hom_inv_id_assoc]
  simp

theorem standard_mono (U : ∀ i, Part (Y i)) : Mono (coproduct U) := by
  have := monic U
  rw [show coproduct U = (first U).inv ≫ (transform (edge U) ≫ (second Y).hom) by
    rw [second,arrow_eq,first,Iso.inv_hom_id_assoc]]
  infer_instance

theorem computes : Cobase.Derived (coproduct U) (gluing D) (cellMap D) (transform D.advance.const) :=
  Cobase.derived_of_mono (standard D) (standard_mono U)

end
end WeakUnits.Geometry.Sites.FamilyAttachment
