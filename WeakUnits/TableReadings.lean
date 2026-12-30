module
public import WeakUnits.ProfilesOfTables

@[expose] public section

/-! # Reading a pure two-dimensional diagram and reconstructing its columns -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

def verticalBlocks (P : Profile 1) (s : Strip G P.shape) : Blocks (Vt (A := free U.next G)) P.outer.len where
  get := portion s
  split := portion_split s

def horizontalBlocks (X : Profile 2) (s : Label G X) : Blocks (H (A := free U.next G)) X.outer.len where
  get := slice s
  split := interval s

theorem vertical_at (s : Strip G P.shape) (i : Fin P.outer.len) :
    (verticalBlocks P s).single i = boxes s i := portion_one s i.isLt

theorem horizontal_at (s : Label G X) (i : Fin X.outer.len) :
    (horizontalBlocks X s).single i = result (X.slot i) (row s i) := Panel.one s i

def record (k : X.large) (s : Label G X) (v : product s = x) : Table x where
  layout := sizeOfShape X
  proper := (proper_iff X).mpr k
  columns := horizontalBlocks X s
  rows i := verticalBlocks (X.slot i) (row s i)
  whole := v
  column := horizontal_at s

theorem lift_rows (P : Profile 1) (s : Blocks (Vt (A := free U.next G)) P.outer.len) :
    ∃ r : Strip G P.shape, verticalBlocks P r = s := by
  obtain ⟨r,e⟩ := Band.build (N := last G) (X := P.outer) P.positive s.single (by
    intro i p
    obtain ⟨_,k⟩ := s.adjacent i p
    exact k.vertical.2.1)
  exact ⟨r,Blocks.ext fun i => (vertical_at r i).trans (e i)⟩

theorem read_rows {s t : Strip G P.shape} (v : verticalBlocks P s = verticalBlocks P t) :
    s = t := by
  apply Band.ext (N := last G) P.positive
  intro i
  exact (vertical_at s i).symm.trans ((congrArg (fun a => a.single i) v).trans (vertical_at t i))

end
end WeakUnits.Cells.Plane.Tiling
