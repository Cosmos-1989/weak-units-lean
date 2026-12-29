module
public import Geometry.MathlibSubdomains
public import Geometry.OrdinaryCategories
public import WeakUnits.ProperBarComparison
public import Mathlib.CategoryTheory.Limits.IsLimit

@[expose] public section

/-! # The two diagrams of proper subpastings in the presheaf category -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Support Theta.Support.Boundary
namespace ProperFaces
variable {C : Theta.Cat} {S : Support C} {z : C.Obj}

abbrev Index (S : Support C) (z : C.Obj) := Categories.Object (faces S z)
abbrev shape (z : C.Obj) : Shape C := z

def domain (A : Part (yo (C := C) z)) :
    Subfunctor (CategoryTheory.yoneda.obj (shape (C := C) z)) where
  obj x := {a | A.has (x := x.unop) a}
  map f _ h := A.stable f.unop h

abbrev J (S : Support C) (z : C.Obj) := domain (S.proper z)
abbrev Sc (S : Support C) (z : C.Obj) := domain (S.core z)

theorem J_iff {x : Shape C} (a : x ⟶ shape (C := C) z) :
    a ∈ (J S z).obj (op x) ↔ ¬ S.active a := S.proper_iff a

theorem thin (p q : Index S z) : Subsingleton (p ⟶ q) :=
  ⟨fun f g => Boundary.thin (p := p.val) (q := q.val) f g⟩

theorem rigid {p q : Index S z} (f : p ⟶ q) (g : q ⟶ p) : p = q :=
  congrArg Categories.Object.mk (Boundary.antisymm (p := p.val) (q := q.val) f g)

def source (S : Support C) (z : C.Obj) : Index S z ⥤ Shape C where
  obj p := p.val.src
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev representables (S : Support C) (z : C.Obj) :=
  source S z ⋙ CategoryTheory.yoneda

variable (D : Cover S z)

def pieces : Index S z ⥤ (Shape C)ᵒᵖ ⥤ Type where
  obj p := (domain (D.piece p.val.src)).toFunctor
  map {p q} f := {
    app := fun x => TypeCat.ofHom (@(along D (p := p.val) (q := q.val) f).app x.unop)
    naturality := fun _ _ g => by
      ext a
      exact Subtype.ext (C.assoc g.unop a.val f.val) }
  map_id p := by
    ext x a
    exact Subtype.ext (C.right a.val)
  map_comp f g := by
    ext x a
    exact Subtype.ext (C.assoc a.val f.val g.val).symm

def assembled : Cocone (pieces D) where
  pt := (domain D.total).toFunctor
  ι := {
    app := fun p => {
      app := fun x => TypeCat.ofHom fun a => tag D (x := x.unop) ⟨p.val,a⟩
      naturality := fun _ _ f => by
        ext a
        exact Subtype.ext (C.assoc f.unop a.val p.val.inc) }
    naturality := fun p q f => by
      ext x a
      exact (same D (x := x.unop) (p := ⟨p.val,a⟩)
        (q := ⟨q.val,(along D (p := p.val) (q := q.val) f).app a⟩) ⟨f,rfl⟩).symm }

end ProperFaces
end
end WeakUnits.Geometry.Sites
