module
public import WeakUnits.PartitionSection
public import WeakUnits.ComputadPartitions
public import WeakUnits.SubdivisionTypes

@[expose] public section

/-! # Base presentations are the full subcategory defined by the top string lengths -/

namespace WeakUnits
open Theta Collapse Interval Stack Rewriting Strict3 Cube CutMaps Cutting Join
noncomputable section

/-- In dimension n, each top string has at most one cell. This test
uses the shape alone, including all lower-dimensional slots. -/
def Theta.NoTopCut : (n : Nat) → (theta n).Obj → Prop
  | 0,_ => True
  | 1,x => Shape.len x ≤ 1
  | n+2,x => ∀ i, NoTopCut (n+1) (Shape.slot x i)

namespace Theta.Fibre
variable {n : Nat} {N : Site.SetPre (theta n)} {r : N.obj (topGlobe n).obj}

def IsBase (p : Fibre N r) : Prop := NoTopCut n p.shape

def bases (N : Site.SetPre (theta n)) (r : N.obj (topGlobe n).obj) :=
  sub (all N r) (IsBase (N := N) (r := r))

def properBases (N : Site.SetPre (theta n)) (r : N.obj (topGlobe n).obj) :=
  sub (all N r) (fun p : Fibre N r => p.IsBase ∧ p.Proper)

theorem proper_iff (h : Nondegenerate (Support.thetaSystem n) N r)
    (k : FiniteOrder (all N r)) (p : Fibre N r) :
    p.Proper ↔ ¬ (all N r).First p :=
  not_congr ((sole h p).trans (Thin.first_iff k (initial h) p).symm)

end Theta.Fibre

namespace Rewriting.Computad
variable {P : Rules} {Z : Three P} {C : Computad Z}

namespace PlanarFibre
variable (r : C.Globe₂)

abbrev slotProjection :=
  Partitions.projection (planeAssembly r.principal.val).slots ((planeBook P).R r.principal.val)
    ((planeBook P).listed r.principal.val)

def projection : BaseSection (Fibre.all C.nerve₂ r)
    (Column.bases (free P).row r.principal.val) (Fibre.IsBase (N := C.nerve₂) (r := r)) :=
  (slotProjection r).along (partitions r) _ (by
    intro u
    erw [partitions_at (r := r) u]
    exact Iff.rfl)

theorem projection_at (p : PlanarFibre r) :
    (projection r).project.app p = (erase p).base :=
  congrArg (fun t : (planeAssembly r.principal.val).Partitions.Obj => t.1) (partitions_at p)

def baseIso : OrderIso (Fibre.bases C.nerve₂ r) (Column.bases (free P).row r.principal.val) :=
  (projection r).identify

def properBaseIso (h : r.principal.val.count ≠ 0) :
    OrderIso (Fibre.properBases C.nerve₂ r) (Column.bases (free P).row r.principal.val).rest :=
  (projection r).punctured Fibre.Proper (fun p _ =>
    Fibre.proper_iff (C.grade₂.reduced C.located₂ r h)
      ((forget r).finite (plane_finite _)) p)

end PlanarFibre

namespace SpatialFibre
variable (r : C.Globe₃)

abbrev slotProjection :=
  Partitions.projection (spaceAssembly r.principal.val).slots ((spaceBook Z).R r.principal.val)
    ((spaceBook Z).listed r.principal.val)

def projection : BaseSection (Fibre.all C.nerve₃ r)
    (Over.all (strict Z).high.stack r.principal.val) (Fibre.IsBase (N := C.nerve₃) (r := r)) :=
  (slotProjection r).along (partitions r) _ (by
    intro u
    erw [partitions_at (r := r) u]
    exact ⟨fun l j => l j.1 j.2,fun l i j => l ⟨i,j⟩⟩)

theorem projection_at (p : SpatialFibre r) :
    (projection r).project.app p = (erase p).base :=
  congrArg (fun t : (spaceAssembly r.principal.val).Partitions.Obj => t.1) (partitions_at p)

def baseIso : OrderIso (Fibre.bases C.nerve₃ r) (Over.all (strict Z).high.stack r.principal.val) :=
  (projection r).identify

def properBaseIso (h : r.principal.val.count ≠ 0) :
    OrderIso (Fibre.properBases C.nerve₃ r) (Over.all (strict Z).high.stack r.principal.val).rest :=
  (projection r).punctured Fibre.Proper (fun p _ =>
    Fibre.proper_iff (C.grade₃.reduced C.located₃ r h)
      ((forget r).finite (spatial_finite _)) p)

end SpatialFibre

end Rewriting.Computad

end
end WeakUnits
