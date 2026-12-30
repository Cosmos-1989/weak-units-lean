module
public import Geometry.PresentationOrdinaryColimit

@[expose] public section

/-! # The ordinary colimit of the proper parts, its map and monicity -/
namespace WeakUnits.Geometry.Sites.PresentationColimits
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment
open CollapseQuotient (Presheaves data)
open FullComparison (asFunctor)
variable {C : Theta.Cat} {P Q : SetPre C} {B D : Part P}

def partialCocone (B D : Part P) : Cocone (parts B D) where
  pt := asFunctor (LocalPair.over B D).asPre
  ι := {
    app := fun i => write (LocalPair.fromPart D i.val)
    naturality := fun i j u => by
      ext x t
      exact Subtype.ext (LocalPair.relation (x := x.unop) u t.val).symm }

variable (c : Cocone (parts B D))

def partLegs (i : Fresh B) : Site.NatMap (cut D i.label).asPre (data c.pt) :=
  arrows _ _ (c.ι.app ⟨i⟩)

theorem part_agree {i j : (Attachment.index B).Obj} (u : (Attachment.index B).Hom i j) :
    (LocalPair.partMap D u).seq (partLegs c j) = partLegs c i :=
  congrArg (arrows (cut D i.label).asPre c.pt)
    (c.w (show (⟨i⟩ : Index B) ⟶ ⟨j⟩ from u))

def partColimit (B D : Part P) : IsColimit (partialCocone B D) where
  desc s := (arrows _ _).symm (LocalPair.compatibleParts D (partLegs s) (part_agree s)).desc.map
  fac _ _ := rfl
  uniq s m e := by
    ext x t
    obtain ⟨i,f,rfl⟩ := LocalPair.covers (B := B) (D := D) (x := x.unop) t
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e ⟨i⟩) x) f

def comparison (B D : Part P) :
    asFunctor (LocalPair.over B D).asPre ⟶ asFunctor (LocalPair.total B) :=
  (partColimit B D).desc ((Cocone.precompose (inclusions B D)).obj (collected B))

theorem comparison_eq (B D : Part P) :
    comparison B D = write (LocalPair.over B D).embed := by
  symm
  exact (partColimit B D).uniq ((Cocone.precompose (inclusions B D)).obj (collected B))
    (write (LocalPair.over B D).embed) (fun _ => rfl)

theorem monic (B D : Part P) : Mono (comparison B D) := by
  rw [comparison_eq]
  apply (NatTrans.mono_iff_mono_app (write (LocalPair.over B D).embed)).mpr
  exact fun x => (mono_iff_injective _).mpr (LocalPair.mono B D x.unop)

end
end WeakUnits.Geometry.Sites.PresentationColimits
