module
public import Geometry.PresentationYoneda

@[expose] public section

/-! # The colimit over all the representables of the presentation category -/
namespace WeakUnits.Geometry.Sites.PresentationColimits
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment
open CollapseQuotient (Presheaves data)
open FullComparison (asFunctor)
variable {C : Theta.Cat} {P Q : SetPre C} {B D : Part P}
variable (B D)

def collected : Cocone (shapes B) where
  pt := asFunctor (LocalPair.total B)
  ι := {
    app := fun i => write (LocalPair.fromShape i.val)
    naturality := fun i j u => by
      ext x t
      exact (LocalPair.relation (x := x.unop) u t).symm }

variable {B} (c : Cocone (shapes B))

def legs (i : Fresh B) : Site.NatMap (yo i.src) (data c.pt) :=
  arrows _ _ (c.ι.app ⟨i⟩)

theorem agree {i j : (Attachment.index B).Obj} (u : (Attachment.index B).Hom i j) :
    (LocalPair.transition u).seq (legs c j) = legs c i :=
  congrArg (arrows (yo i.src) c.pt)
    (c.w (show (⟨i⟩ : Index B) ⟶ ⟨j⟩ from u))

def totalColimit (B : Part P) : IsColimit (collected B) where
  desc s := (arrows _ _).symm (LocalPair.glue (legs s) (agree s))
  fac _ _ := rfl
  uniq s m e := by
    ext x t
    refine Quot.inductionOn t ?_
    intro a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e ⟨a.atShape⟩) x) a.leg

end
end WeakUnits.Geometry.Sites.PresentationColimits
