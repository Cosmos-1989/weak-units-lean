module
public import Geometry.SliceStraightening
public import WeakUnits.SimplexSystemLocalization
public import Mathlib.CategoryTheory.Elements

@[expose] public section

/-! # Local systems as functors from the Mathlib category of elements -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections.Elements
open Theta.Bisimplex.Total.SimplexIndex
open Ordinary (RelFun Relative LocalizedInverses DiagramInverses Zigzag)
variable {S : Pasting.Simp}

abbrev Index (S : Pasting.Simp) := (diagram S).Elements

def cell (x : Index S) : Cell S := ⟨x.obj.unop.len,x.val⟩
def element (x : Cell S) : Index S := (diagram S).elementsMk (op ⦋x.1⦌) x.2

def edge {x y : Index S} (f : x ⟶ y) : Edge (cell y) (cell x) :=
  ⟨operator f.hom.unop,f.map_val⟩
def operatorMap {x y : Cell S} (f : Edge x y) : element y ⟶ element x :=
  ⟨(simplexHom f.val).op,f.property⟩

def asFunctor (D : Values S) : Index S ⥤ SSet.{0} where
  obj x := diagram (D.obj (cell x))
  map f := arrow (D.res (edge f))
  map_id x := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun t =>
    D.unit (a := cell x) t
  map_comp f g := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun t =>
    (D.comp (edge g) (edge f) t).symm

def transformation {D E : Values S} (f : Change D E) : asFunctor D ⟶ asFunctor E where
  app x := arrow (f.val (cell x))
  naturality _ _ u := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun t =>
    f.natural (edge u) t

def asValues (F : Index S ⥤ SSet.{0}) : Values S where
  obj x := fromSet (F.obj (element x))
  res f := extract (F.map (operatorMap f))
  unit {a _} t := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id (element a)) _) t
  comp f g t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp (operatorMap g) (operatorMap f)).symm _) t

def asChange {F G : Index S ⥤ SSet.{0}} (f : F ⟶ G) : Change (asValues F) (asValues G) where
  val x := extract (f.app (element x))
  natural u t := ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (operatorMap u)) _) t

end Sections.Elements
end
end WeakUnits.Geometry.KanQuillen
