module
public import Geometry.FreeFibreCategories
public import Geometry.ReindexStrict
public import WeakUnits.FreeBases

@[expose] public section

/-! # The actual full subcategories of base presentations -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open Theta Site Collapse Dimension
namespace Labelled
variable {N M : SetPre (theta n)} {r : N.obj (topGlobe n).obj}
    {s : M.obj (topGlobe n).obj}

open WeakUnits.Join (sub)
open ObjectProperty (homMk)

variable (P : Fibre N r → Prop)

def satisfies : ObjectProperty (Labelled N r) := fun p => P p.data

abbrev Selected := (satisfies P).FullSubcategory
abbrev Ordered := Obj (sub (Fibre.all N r) P)

def readSub : Selected P ⥤ Ordered P where
  obj p := ⟨p.obj.data,p.property⟩
  map f := homOfLE ⟨f.hom.val,f.hom.property⟩

def liftSub (h : Fibre.Rigid N r) : Ordered P ⥤ Selected P where
  obj x := ⟨⟨x.val⟩,x.property⟩
  map f := homMk ((recover h).map (homOfLE (leOfHom f)))
  map_id _ := ObjectProperty.hom_ext _ (unique h _ _)
  map_comp _ _ := ObjectProperty.hom_ext _ (unique h _ _)

def subIso (h : Fibre.Rigid N r) : IsoCat (Selected P) (Ordered P) where
  functor := readSub P
  inverse := liftSub P h
  unit_eq := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ObjectProperty.hom_ext _ (unique h _ _)
  counit_eq := functor_ext fun _ => rfl

abbrev Bases (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) :=
  Selected (Fibre.IsBase (N := N) (r := r))

abbrev ProperBases (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) :=
  Selected (fun p : Fibre N r => p.IsBase ∧ p.Proper)

def baseIso (h : Fibre.Rigid N r) :
    IsoCat (Bases N r) (Obj (Fibre.bases N r)) := subIso _ h

def properBaseIso (h : Fibre.Rigid N r) :
    IsoCat (ProperBases N r) (Obj (Fibre.properBases N r)) := subIso _ h

def forgetBase (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) :
    Bases N r ⥤ Labelled N r :=
  (satisfies (Fibre.IsBase (N := N) (r := r))).ι

def forgetProper (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) :
    ProperBases N r ⥤ Punctured N r where
  obj p := ⟨p.obj,p.property.2⟩
  map f := homMk f.hom

instance : (forgetProper N r).Faithful where
  map_injective e := ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) e)

instance : (forgetProper N r).Full where
  map_surjective f := ⟨homMk f.hom,rfl⟩

end Labelled

end
end WeakUnits.Geometry.Subdivision
