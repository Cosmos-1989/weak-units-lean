module
public import WeakUnits.UniversalSubdomains

@[expose] public section

/-! # The original labels at height four after reindexing the two-dimensional source -/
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
open Domains (onPart)

variable (p : AtThree.FullLabels P R) (a : StrictMap Y.out P)

/-- The same strict input read in the comparison on the canonical model. -/
abbrev readInput := input p (readPlane X Y a)

theorem read_scene :
    (present₂ X Y R).total.to.app (readInput X Y p a).scene = ((on₄ a).seq p).label := by
  have e := ends₂_eq (A := fun _ => P) (fun _ => p)
    (fun _ => readPlane X Y a)
  have g := congrFun e 0
  change _ = (readInput X Y p a).scene at g
  rw [← g]
  refine composite_end at₂.hi (planeIso X Y) (C := fun _ => P)
    (D := Presents.lower₂ R) (fun _ => lab₂ p) (fun _ => a) (up₂ X Y R) 0 _ ?_
  unfold up₂
  erw [Domains.total_seq]
  exact (congrArg (move₃ R (P := Y.out) (face_void₄ X Y)).total.to.app
      (track₂ p a (face_void₃ X Y))).trans (track₃ p a (face_void₄ X Y))

theorem read_altered (t : Y.NewValues a) :
    (present₂ X Y R).total.to.app
        ((readInput X Y p a).replace (readValues X Y a t)).scene =
      ((on₄ (Y.replaceFaces a t)).seq p).label := by
  rw [← read_scene X Y p (Y.replaceFaces a t)]
  unfold readInput
  rw [read_replacement]
  rfl

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
