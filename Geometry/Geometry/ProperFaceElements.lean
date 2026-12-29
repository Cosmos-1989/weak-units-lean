module
public import Geometry.YonedaFaceColimit
public import Geometry.OrdinaryBarNerve
public import Geometry.ThinCategories
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section

/-! # The ordinary category of elements and its full fibre at one section -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Support Theta.Support.Boundary
namespace ProperFaces
variable {C : Theta.Cat} {S : Support C} {z : C.Obj}

variable (D : Cover S z) (x : (Shape C)ᵒᵖ)

abbrev values := pieces D ⋙ (CategoryTheory.evaluation (Shape C)ᵒᵖ (Type)).obj x

def bundle : IsoCat (Categories.Object (elements D x.unop)) (values D x).Elements where
  functor := {
    obj := fun p => (values D x).elementsMk ⟨p.val.1⟩ p.val.2
    map := fun f => ⟨f.val,f.property⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  inverse := {
    obj := fun p => ⟨⟨p.obj.val,p.val⟩⟩
    map := fun f => ⟨f.hom,f.map_val⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  unit_eq := rfl
  counit_eq := rfl

def chains : (simplicial (hocolim D)).obj x ≅ CategoryTheory.nerve (values D x).Elements :=
  Categories.barNerve (elements D x.unop) ≪≫ Subdivision.nerveOfIso (bundle D x)

def atSection (a : D.total.asPre.obj x.unop) : ObjectProperty (values D x).Elements :=
  fun p => tag D (x := x.unop) ⟨p.obj.val,p.val⟩ = a

abbrev Supporters (a : D.total.asPre.obj x.unop) := (atSection D x a).FullSubcategory

def root (a : D.total.asPre.obj x.unop) : Supporters D x a :=
  ⟨(bundle D x).functor.obj ⟨origin D a⟩,tag_origin D a⟩

def initial_support (a : D.total.asPre.obj x.unop) : IsInitial (root D x a) := by
  refine IsInitial.ofUniqueHom (fun p => ?_) (fun p f => ?_)
  · let h := initial D (x := x.unop) ⟨p.obj.obj.val,p.obj.val⟩ a p.property
    exact ⟨⟨h.choose.val,h.choose.property⟩⟩
  · ext1
    apply CategoryTheory.Functor.Elements.Hom.ext
    exact (thin _ _).elim _ _

end ProperFaces
end
end WeakUnits.Geometry.Sites
