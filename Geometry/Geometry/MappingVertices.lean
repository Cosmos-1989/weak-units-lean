module
public import Geometry.DiagramComponents
public import WeakUnits.MappingDetection

@[expose] public section

/-! # Vertices and paths of the full mapping simplicial set -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

open SSet
open Rezk.Kan (MapSpace Homotopic name atTime evaluate)
namespace Vertical

abbrev maps (X Y : Space.{u} 1) := Large.nerve (MapSpace X Y)

def vertex (f : Tamsamani.Hom X Y) : (maps X Y) _⦋0⦌ :=
  (name f).app (p := ()) (k := 0) PUnit.unit

def evaluateVertex (a : (maps X Y) _⦋0⦌) : Tamsamani.Hom X Y where
  app {p k} x := a.app (x,Op.drop p,Delta.drop k)
  nat b t x := a.nat b t (x,Op.drop _,Delta.drop _)

def vertices (X Y : Space.{u} 1) : Tamsamani.Hom X Y ≃ (maps X Y) _⦋0⦌ where
  toFun := vertex
  invFun := evaluateVertex
  left_inv _ := rfl
  right_inv a := by
    apply Tamsamani.Hom.ext
    intro p k x
    exact congrArg a.app (Prod.ext rfl (Prod.ext (Op.to_zero x.2.1).symm (Delta.to_zero x.2.2).symm))

def trace (t : (maps X Y) _⦋1⦌) : Tamsamani.Hom (Transfer.cylinder X) Y where
  app {p _} z := t.app (z.2,Op.drop p,z.1)
  nat b s z := t.nat b s (z.2,Op.drop _,z.1)

def edge (h : Tamsamani.Hom (Transfer.cylinder X) Y) : (maps X Y) _⦋1⦌ where
  app x := h.app (x.2.2,x.1)
  nat b s x := h.nat b s (x.2.2,x.1)

theorem src (t : (maps X Y) _⦋1⦌) :
    evaluateVertex ((maps X Y).δ 1 t) = evaluate (trace t) 0 := by
  change evaluateVertex ((maps X Y).map (SimplexCategory.δ 1).op t) = _
  rw [SimplexCategory.δ_one_eq_const]
  rfl

theorem dst (t : (maps X Y) _⦋1⦌) :
    evaluateVertex ((maps X Y).δ 0 t) = evaluate (trace t) 1 := by
  change evaluateVertex ((maps X Y).map (SimplexCategory.δ 0).op t) = _
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

theorem connected {a b : (maps X Y) _⦋0⦌} (t : Edge a b) :
    Homotopic (evaluateVertex a) (evaluateVertex b) :=
  Homotopic.of_edge (trace t.edge)
    ((src t.edge).symm.trans (congrArg evaluateVertex t.src_eq))
    ((dst t.edge).symm.trans (congrArg evaluateVertex t.tgt_eq))

def path (h : Tamsamani.Hom (Transfer.cylinder X) Y) :
    Edge (X := maps X Y) (vertex (evaluate h 0)) (vertex (evaluate h 1)) :=
  Edge.mk (edge h) ((vertices X Y).symm.injective (src (edge h)))
    ((vertices X Y).symm.injective (dst (edge h)))

end Vertical
end
end WeakUnits.Geometry.Bisimplicial
