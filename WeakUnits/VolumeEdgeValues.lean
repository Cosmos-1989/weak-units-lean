module
public import WeakUnits.VolumeFaceValues

@[expose] public section

/-! # Underlying paths and vertices of a based three-globe -/
namespace WeakUnits.Rewriting
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Interval Interval.Enriched Interval.Stack Strict3
noncomputable section
variable {P : Rules} {Z : Three P} {D : Computad Z}

open StrictTower.Globes (face)
open Interval.Enriched.Boundary (Based)

namespace Strict3.Sheet
variable {E : Type} {M : Strict3 E}

def wire (p : M.Sheet (disk 3 1)) : List E :=
  objectAt M.inside (arrowAt M.outside p)

theorem wire_inj : Function.Injective (wire (M := M)) :=
  fun _ _ h => arrow_one M.outside (object_one M.inside h)

theorem wire_face (p : M.Sheet (disk 3 2)) (e : Bool) :
    wire (p.pull (face 3 1 e)) =
      if e then M.high.dst p.point.total else M.high.src p.point.total := by
  refine (congrArg (objectAt M.inside) (at_up M.outside p (face 2 0 e))).trans ?_
  cases e
  · exact at_src M.inside (arrowAt M.outside p)
  · exact at_dst M.inside (arrowAt M.outside p)

theorem wire_value (p : M.Sheet (topGlobe 3).obj) (e : Bool) :
    wire ((p.pull (face 3 2 false)).pull (face 3 1 e)) =
      if e then M.high.dst p.principal else M.high.src p.principal := by
  have h := (p.pull (face 3 2 false)).point.total_src
  have u : M.s.app (p.pull (face 3 2 false)).point.total = M.s.app p.principal :=
    h.trans (p.point_value false)
  rw [wire_face,← M.s.dst,← M.s.src,u,M.s.dst,M.s.src]

end Strict3.Sheet

namespace Computad

def edgeValue (p : D.Globe₃) (e : Bool) :=
  D.nerve₃.res (face 3 1 e) (D.nerve₃.res (face 3 2 false) p)

def exteriorWord (p : D.Globe₃) (e : Bool) : List P.Edge :=
  if e then p.principal.val.src.dst else p.principal.val.src.src

theorem edges_eq (p q : D.Globe₃) (e f : Bool) :
    edgeValue p e = edgeValue q f ↔
      p.src = q.src ∧ exteriorWord p e = exteriorWord q f := by
  have w : ((p.sheet.pull (face 3 2 false)).pull (face 3 1 e)) =
      ((q.sheet.pull (face 3 2 false)).pull (face 3 1 f)) ↔
      exteriorWord p e = exteriorWord q f := by
    rw [← (Sheet.wire_inj (M := strict Z)).eq_iff,Sheet.wire_value,Sheet.wire_value]
    rfl
  refine ⟨fun h => ⟨?_,w.mp (congrArg Based.data h)⟩,fun h => ?_⟩
  · exact congrArg (fun t : D.Face₃ (disk 3 1) => t.src) h
  · exact Based.same (w.mpr h.2) 0 (Nat.zero_le _) h.1

def vertexValue (p : D.Globe₃) (e : Bool) :=
  D.nerve₃.res (face 3 0 e) (edgeValue p false)

def endpoint (p : D.Globe₃) (e : Bool) : D.graph.Obj := if e then p.dst else p.src

theorem vertex_value (p : D.Globe₃) (e : Bool) :
    (show D.Face₃ (disk 3 0) from vertexValue p e).src = endpoint p e := by
  cases e <;> rfl

theorem vertices_eq (p q : D.Globe₃) (e f : Bool) :
    vertexValue p e = vertexValue q f ↔ endpoint p e = endpoint q f := by
  rw [← vertex_value,← vertex_value]
  refine ⟨congrArg (fun t : D.Face₃ (disk 3 0) => t.src),fun h => ?_⟩
  exact Based.same (object_one (strict Z).outside rfl) 0 (Nat.zero_le _) h

end Computad

end
end WeakUnits.Rewriting
