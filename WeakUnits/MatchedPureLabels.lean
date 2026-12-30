module
public import WeakUnits.PairedUpperComparison
public import WeakUnits.PureIntrinsic
public import WeakUnits.ClassifyingPureSquares

@[expose] public section

/-! # The two pure labels agree after pullback along the same strict legs -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}
open FourNerve
variable {X : Pre (theta 4)}
variable {B : Four.{0}} {W : Pre (siteCat 4)} {w : AtThree.FullLabels B W}
    {Y : Pre (theta 4)} {u : Presents X Z} {t : Presents Y W}
    {p : StrictMap A B} {g : Transform X Y} {r : Transform Z W}
open FourNerve (real)
namespace SingleIndex

theorem labelled_span (u : Presents X Z)
    (k : Outer.CompleteSegal X) (z : Rect.Multi.Top X) (s t : Chart Z) :
    ∃ (U : Four.{0}) (p : StrictMap U s.obj) (q : StrictMap U t.obj), CoversAll p ∧ CoversAll q ∧
      (chartSpace U Z).cls ((on₄ p).seq s.label) = (chartSpace U Z).cls ((on₄ q).seq t.label) := by
  have c := comparison s t
  let H := common u k z
  let m := PairedTower.build (sides s t) H c.middle
  refine ⟨m.total H (),((m.both H).leg 0).val (),((m.both H).leg 1).val (),
    m.projections H c () 0,m.projections H c () 1,?_⟩
  obtain ⟨a,l,_⟩ := TopPairs.compare m.comparison H.segal H
  apply Quotient.sound
  apply Components.Path.step
  exact ⟨a.val (),
    congrArg (fun x => Indexed.Section.val x ()) (l 0),
    congrArg (fun x => Indexed.Section.val x ()) (l 1)⟩

end SingleIndex
end
end WeakUnits.Theta.Indexed
