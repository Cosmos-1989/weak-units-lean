module
public import WeakUnits.IntrinsicReplacements

@[expose] public section

/-! # Reindexing a changed assignment without changing its lower skeleton -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Positive Positive.PureSite
open Positive.PureSite.Term (Cell Direct Closed sections)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q A B : Four.{0}}
    {I O : Type} {U V : SetPre (siteCat n)}

open Positive.PureSite.Term (AtomicFamily)
namespace Adjoin
open Assignment Canonical
variable (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out)
open Cells.Plane.Comparison
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}
open Pasting.Arc (atEnd Joins)

variable (a : StrictMap Y.out P) (t : Y.NewValues a)

abbrev readPlane := (planeIso X Y).hom.seq a

theorem read_inc :
    (faces (sides₂ X Y)).inc.seq (readPlane X Y a) = X.pathIso.hom.seq (Y.attach.inc.seq a) :=
  congrArg (fun f => f.seq a) (on_faces X Y).1

theorem read_face (i : Y.labels) :
    move (readPlane X Y a).two ((faces (sides₂ X Y)).val i) =
      move a.two (Y.attach.val i) :=
  congrArg (move a.two) ((on_faces X Y).2 i)

/-- Give the changed values to the canonical free extension, retaining
the actual map on the path skeleton of the original assignment. -/
def reindexed : Assignment at₂ (P := free₁ X.E) (sides₂ X Y) P where
  inc := (faces (sides₂ X Y)).inc.seq (readPlane X Y a)
  val := (Y.altered a t).val
  side i := by
    rw [read_inc]
    exact ((Y.altered a t).rebase X.pathIso).side i

def readValues : Changes.Values (readPlane X Y a) := (reindexed X Y a t).eval

theorem read_replacement :
    readPlane X Y (Y.replaceFaces a t) =
      Changes.change (readPlane X Y a) (readValues X Y a t) := by
  apply Assignment.unique (faces (sides₂ X Y)) (free_planes (sides₂ X Y))
  apply Assignment.ext
  · refine (read_inc X Y _).trans ?_
    rw [Y.replacement_base,← read_inc]
    exact Short.ext₁ rfl rfl
  intro i
  exact (read_face X Y _ i).trans ((Y.replacement_face a t i).trans
    ((reindexed X Y a t).eval_val i).symm)

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
