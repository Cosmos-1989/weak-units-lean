module
public import Geometry.GridModelTests
public import Geometry.GlobalTamsamani

@[expose] public section

/-! # A relative category of all grids with the model weak equivalences -/
namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta.Positive.Rect (product)
open Sites (Presented)
noncomputable section
variable {n : ℕ} {F G H : Diagrams n} (P : Presented (product n))
namespace Models
open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open ObjectProperty (homMk)

def all (P : Presented (product n)) : Relative.{1,0} where
  toCategory := Categories.read (Diagrams n)
  weak u := tests P u

theorem marking (u : F ⟶ G) : letI := structureOn P
    (all P).weak (a := F) (b := G) u ↔ WeakEquivalence u :=
  (weak P u).symm

def reindex : RelFun (all P) P.ambient where
  obj F := indexed F
  map u := indexedMap u
  one := (diagrams n).functor.map_id
  mul f g := (diagrams n).functor.map_comp f g
  weak _ w := w

theorem reindex_detects : Tamsamani.DetectsWeak (reindex P) := fun _ => Iff.rfl

abbrev Target (n : ℕ) := all (truncatedGrid n)

def includeFibrant (n : ℕ) : RelFun (Multi.complete n) (Target n) where
  obj X := X.obj
  map f := f.hom
  one _ := rfl
  mul _ _ := rfl
  weak f h := (truncatedGrid n).inverts_pointwise (indexedMap f.hom) h

def replace (n : ℕ) : RelFun (Target n) (Multi.complete n) where
  obj X := ⟨(reflect (truncatedGrid n)).obj X,replaced (truncatedGrid n) X⟩
  map f := homMk ((reflect (truncatedGrid n)).map f)
  one X := ObjectProperty.hom_ext _ ((reflect (truncatedGrid n)).map_id X)
  mul f g := ObjectProperty.hom_ext _ ((reflect (truncatedGrid n)).map_comp f g)
  weak f h := (evaluated _).mpr ((detect (truncatedGrid n) f).mp h)

theorem detects_replace (n : ℕ) : Tamsamani.DetectsWeak (replace n) :=
  fun f => (evaluated ((reflect (truncatedGrid n)).map f)).trans (detect (truncatedGrid n) f).symm

end Models
end
end WeakUnits.Geometry.Multi.Global
