module
public import Geometry.DerivedTupleTheorem
public import WeakUnits.OrdinalVertices
public import WeakUnits.TupleComparison

@[expose] public section

/-! # The category of varying simplicial rows with specified tuples of vertices -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp move_natural)
open Theta.Positive.Unital.Ordinal (atVertex)
variable {I : Theta.Cat}

structure Index (I : Theta.Cat) where
  base : Full (delta I)
  len : ℕ
  points : Tuple.Points (read base) len

namespace Index
variable {x y z : Index I}

structure Map (x y : Index I) where
  diagram : x.base ⟶ y.base
  operator : Pasting.Arrow y.len x.len
  fixed : ∀ i, ((readMap diagram).val (0,I.pt)).app (x.points (atVertex operator i)) = y.points i

theorem Map.ext {f g : Map x y} (h : f.diagram = g.diagram) (r : f.operator = g.operator) :
    f = g := by
  cases f
  cases g
  congr

def identity (x : Index I) : Map x x :=
  ⟨𝟙 _,Pasting.Arrow.ident _,fun _ => rfl⟩

def thenMap (f : Map x y) (g : Map y z) : Map x z where
  diagram := f.diagram ≫ g.diagram
  operator := g.operator.comp f.operator
  fixed i := (congrArg ((readMap g.diagram).val (0,I.pt)).app
    (f.fixed (atVertex g.operator i))).trans (g.fixed i)

instance : Category (Index I) where
  Hom := Map
  id := identity
  comp := thenMap
  id_comp _ := Map.ext (Category.id_comp _) rfl
  comp_id _ := Map.ext (Category.comp_id _) rfl
  assoc _ _ _ := Map.ext (Category.assoc _ _ _) rfl

abbrev underlying (f : x ⟶ y) := Map.diagram f
abbrev opMap (f : x ⟶ y) := Map.operator f

theorem fixed (f : x ⟶ y) (j : Fin (y.len+1)) :
    ((readMap (underlying f)).val (0,I.pt)).app (x.points (atVertex (opMap f) j)) =
      y.points j := Map.fixed f j
end Index

end
end WeakUnits.Geometry.Sites.InnerTuples
