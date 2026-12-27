module
public import Geometry.ThinCategories
public import Geometry.RealizedDiagrams
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section

/-! # The category of active maps with a fixed principal label -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open Theta (theta Fibre)
open Theta.Collapse (topGlobe)
open Theta.Site (SetPre)
open ObjectProperty (homMk)
variable {N : SetPre (theta n)} {r : N.obj (topGlobe n).obj}

/-- A labelled shape remembers its nondegenerate labelling and its principal cell. -/
structure Labelled (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) where
  data : Fibre N r

namespace Labelled
abbrev Arrows (p q : Labelled N r) :=
  {f : (theta n).hom p.data.shape q.data.shape //
    (Theta.Support.thetaSystem n).active f ∧ N.res f q.data.label = p.data.label}

instance : SmallCategory (Labelled N r) where
  Hom := Arrows
  id _ := ⟨_,(Theta.Support.thetaSystem n).active_id _,N.ident _⟩
  comp {_ _ z} f g := ⟨_,(Theta.Support.thetaSystem n).active_mul f.property.1 g.property.1,
    (N.comp f.val g.val z.data.label).symm.trans ((congrArg (N.res f.val) g.property.2).trans
      f.property.2)⟩
  id_comp f := Subtype.ext ((theta n).left f.val)
  comp_id f := Subtype.ext ((theta n).right f.val)
  assoc f g t := Subtype.ext ((theta n).assoc f.val g.val t.val)

def shape (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) :
    Labelled N r ⥤ Sites.Shape (theta n) where
  obj p := p.data.shape
  map f := f.val

instance : (shape N r).Faithful where
  map_injective h := Subtype.ext h

def read (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) :
    Labelled N r ⥤ Obj (Fibre.all N r) where
  obj p := p.data
  map f := homOfLE ⟨f.val,f.property⟩

theorem unique (h : Fibre.Rigid N r) {p q : Labelled N r} (u v : p ⟶ q) : u = v :=
  Subtype.ext (h p.data q.data _ _ u.property.1 v.property.1 u.property.2 v.property.2)

def recover (h : Fibre.Rigid N r) : Obj (Fibre.all N r) ⥤ Labelled N r where
  obj x := ⟨x⟩
  map {x y} f := by
    have e : Fibre.Refines (N := N) (r := r) x y := leOfHom f
    exact ⟨e.choose,e.choose_spec⟩
  map_id _ := unique h _ _
  map_comp _ _ := unique h _ _

def strictIso (h : Fibre.Rigid N r) : IsoCat (Labelled N r) (Obj (Fibre.all N r)) where
  functor := read N r
  inverse := recover h
  unit_eq := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => unique h _ _
  counit_eq := functor_ext fun _ => rfl

def proper (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) :
    ObjectProperty (Labelled N r) := fun p => p.data.Proper

abbrev Punctured (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) :=
  (proper N r).FullSubcategory

def readProper (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) :
    Punctured N r ⥤ Obj (Fibre.proper N r) where
  obj p := ⟨p.obj.data,p.property⟩
  map f := homOfLE ⟨f.hom.val,f.hom.property⟩

def recoverProper (h : Fibre.Rigid N r) :
    Obj (Fibre.proper N r) ⥤ Punctured N r where
  obj x := ⟨⟨x.val⟩,x.property⟩
  map f := homMk ((recover h).map (homOfLE (leOfHom f)))
  map_id _ := ObjectProperty.hom_ext _ (unique h _ _)
  map_comp _ _ := ObjectProperty.hom_ext _ (unique h _ _)

def puncturedIso (h : Fibre.Rigid N r) :
    IsoCat (Punctured N r) (Obj (Fibre.proper N r)) where
  functor := readProper N r
  inverse := recoverProper h
  unit_eq := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ObjectProperty.hom_ext _ (unique h _ _)
  counit_eq := functor_ext fun _ => rfl

end Labelled

end
end WeakUnits.Geometry.Subdivision
