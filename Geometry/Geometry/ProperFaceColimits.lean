module
public import Geometry.ProperFaceDiagrams

@[expose] public section

/-! # Gluing a cocone by its value at the least supporting face -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Support Theta.Support.Boundary
namespace ProperFaces
variable {C : Theta.Cat} {S : Support C} {z : C.Obj}

variable (D : Cover S z) (s : Cocone (pieces D))

def glue (x : (Shape C)ᵒᵖ) (a : D.total.asPre.obj x.unop) : s.pt.obj x :=
  (s.ι.app ⟨(origin D a).1⟩).app x (origin D a).2

theorem glue_tag (x : (Shape C)ᵒᵖ) (p : (elements D x.unop).Obj) :
    glue D s x (tag D p) = (s.ι.app ⟨p.1⟩).app x p.2 := by
  let a := tag D p
  obtain ⟨d,_⟩ := initial D p a rfl
  have h : (s.ι.app ⟨p.1⟩).app x ((Boundary.diagram D x.unop).act d.val (origin D a).2) =
      glue D s x (tag D p) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (s.w
      (show (⟨(origin D a).1⟩ : Index S z) ⟶ ⟨p.1⟩ from d.val)) x) (origin D a).2
  exact h.symm.trans (congrArg (fun u => (s.ι.app ⟨p.1⟩).app x u) d.property)

def mediator : (domain D.total).toFunctor ⟶ s.pt where
  app x := TypeCat.ofHom (glue D s x)
  naturality := by
    intro x y f
    ext a
    let p := origin D (x := x.unop) a
    have k : tag D ((pull D f.unop).obj p) =
        (domain D.total).toFunctor.map f a :=
      ((augmentation D).natural (n := 0) f.unop (Bar.String.const p 0)).trans
        (congrArg (D.total.asPre.res f.unop) (tag_origin D a))
    exact (congrArg (glue D s y) k.symm).trans
      ((glue_tag D s y ((pull D f.unop).obj p)).trans
        (ConcreteCategory.congr_hom ((s.ι.app ⟨p.1⟩).naturality f) p.2))

def colimiting : IsColimit (assembled D) where
  desc := mediator D
  fac t p := by
    ext x a
    exact glue_tag D t x ⟨p.val,a⟩
  uniq t f h := by
    ext x a
    let p := origin D (x := x.unop) a
    exact (congrArg (fun u => f.app x u) (tag_origin D (x := x.unop) a).symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (h ⟨p.1⟩) x) p.2)

abbrev cores (ng : ¬ S.globe z) := pieces (faceCores ng)

def core_colimit (ng : ¬ S.globe z) : IsColimit (assembled (faceCores ng)) :=
  colimiting _

end ProperFaces
end
end WeakUnits.Geometry.Sites
