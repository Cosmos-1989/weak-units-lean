module
public import WeakUnits.TranslationFactors

@[expose] public section

variable {width : Nat}

/-! # The actual strict action agrees with substitution of the chosen walking point on the marked nerve -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

variable {U : Tower width A.next n} {h : d < width} {x : A.X a} {e : d+1+n ≤ width}
    {q : U.layer.X (bd x x)}

open Tower.Tensor

theorem Span.Regular.marked [UpToFour width] {b : A.Ends} {v : Span U b} (r : U.Recursive) (g : v.Regular) :
    v.action.Marked :=
  (Strict.marked_cells ((cellular_iff _).mp g.1) r _).mpr g.2.2.2.2

variable (r : U.Recursive) (c : Closed h U.marks a) (t : Choice e U q) (y : A.X a)
include r c

theorem left_marked [UpToFour width] : (leftSpan h t y).action.Marked :=
  (left_regular ((cellular_iff _).mpr r) ((closedAt_iff a r).mp c) t y).marked r

theorem right_marked [UpToFour width] : (rightSpan h t y).action.Marked :=
  (right_regular ((cellular_iff _).mpr r) ((closedAt_iff a r).mp c) t y).marked r

theorem left_nerve [UpToFour width] :
    Labels.arrowAt (left_marked r c t y) () =
      (nervePair (root (d+1) width) (homs x y) (resolution _ _ e).recursive r ()).seq
        (Selector.leftAction (table h c) x y (t.selector r).markedMap) := by
  let p := product (root (d+1) width) (homs x y) (point _ _ e) U
  apply Marking.Hom.ext
  refine Mor.ext fun i m s => ?_
  refine ((leftOp h x y).coordinates (p.fst.seq t.map) p.snd i () s).trans ?_
  refine Eq.trans (congrArg (fun z => (U.system.atShape i).op (high h x x y) z
    ((p.snd.onNerve.atShape i).val () s)) (Strict.app_seq p.fst t.map i () s)) ?_
  exact (strict_left (t := i) (x := x) (y := y) c (t.selector r).markedMap _ _).symm

theorem right_nerve [UpToFour width] :
    Labels.arrowAt (right_marked r c t y) () =
      (nervePair (homs y x) (root (d+1) width) r (resolution _ _ e).recursive ()).seq
        (Selector.rightAction (table h c) y x (t.selector r).markedMap) := by
  let p := product (homs y x) (root (d+1) width) U (point _ _ e)
  apply Marking.Hom.ext
  refine Mor.ext fun i m s => ?_
  refine ((rightOp h x y).coordinates p.fst (p.snd.seq t.map) i () s).trans ?_
  refine Eq.trans (congrArg ((U.system.atShape i).op (high h y x x)
    ((p.fst.onNerve.atShape i).val () s)) (Strict.app_seq p.snd t.map i () s)) ?_
  exact (strict_right (t := i) (x := x) (y := y) c (t.selector r).markedMap _ _).symm

end
end WeakUnits.Cells.Native.J
