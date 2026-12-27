module
public import WeakUnits.PureRows
public import WeakUnits.ClassifyingPureSquares

@[expose] public section

/-! # Agreement of the pure and rectangular comparison criteria -/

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

namespace PureRows
open Native.Recognition.Rectangular (invariant single)
open PureSquare (rowOf readMap)
open Classified (restricted)
variable {u : Presents X Z} {l : Rectangular.Label A X}

/-- The pure label and the coherent rectangular label agree after
transport of the target, in the derived mapping space of rectangles. -/
def Matches (u : Presents X Z) (v : AtThree.FullLabels A Z) (l : Rectangular.Label A X) :=
  (rows (nerve A) Z).cls ((post (nerve A) u).app l) =
    (rows (nerve A) Z).cls ((read (all A) PUnit.unit Z).app v)

theorem matches_strict (u : Presents X Z)
    (q : Mor (nerve A) (Positive.restrict (site 4) X)) :
    Matches u (restricted q u) (rowOf q) :=
  congrArg (fun h => (rows (nerve A) Z).cls (Map.app h q.plain))
    (square (all A) PUnit.unit u).symm

variable (k : Outer.CompleteSegal X)
include k

theorem matches_exist (u : Presents X Z) (v : AtThree.FullLabels A Z) :
    ∃ l : Rectangular.Label A X, Matches u v l :=
  (post_equiv _ u k.fibrant.injective).onto _

theorem matches_unique {l' : Rectangular.Label A X} (h : Matches u v l)
    (t : Matches u v l') : (rowSpace (nerve A) X).cls l = (rowSpace (nerve A) X).cls l' :=
  (post_equiv _ u k.fibrant.injective).one (Eq.trans h (Eq.symm t))

theorem strict_iff (e : Matches u v l)
    (q : Mor (nerve A) (Positive.restrict (site 4) X)) :
    (chartSpace A Z).cls (restricted q u) = (chartSpace A Z).cls v ↔
      (rowSpace (nerve A) X).cls (rowOf q) = (rowSpace (nerve A) X).cls l := by
  have h := matches_strict u q
  constructor
  · intro c
    exact (post_equiv _ u k.fibrant.injective).one
      (Eq.trans h ((congrArg (read (all A) PUnit.unit Z).components c).trans (Eq.symm e)))
  intro c
  exact (read_equiv (all A) PUnit.unit u k.fibrant).one
    ((Eq.symm h).trans ((congrArg (post (nerve A) u).components c).trans e))

theorem induces_iff (e : Matches u v l) (f : Transform (real A) X) :
    InducesLabel u v f ↔
      (rowSpace (nerve A) X).cls (rowOf (readMap f)) = (rowSpace (nerve A) X).cls l :=
  strict_iff k e (readMap f)

variable (z : Rect.Multi.Top X)

include z in
/-- The two comparison conventions of Section 8 agree for every
matching pair, independently of choices of representatives. -/
theorem comparison_iff (e : Matches u v l) :
    ComponentComparison v ↔ Rectangular.Tests A l := by
  constructor
  · intro c
    obtain ⟨q,b⟩ := positive_lift (N := all A) (a := PUnit.unit) u k.fibrant v
    have h := (strict_iff k e q).mp b
    exact (invariant (U := tower A) (Y := fun _ => X)
      (u := single (T := tower A) (rowOf q)) (v := single (T := tower A) l)
      (fun _ => k) (fun _ => h)).mp
      (PureSquare.rowTests (u := u) k q (c.along u.fibrant b.symm))
  intro h
  obtain ⟨r,f,d,w⟩ := Rectangular.recognition k z h
  exact ((induces_iff k e f).mpr d).comparison w r

end PureRows
end
end WeakUnits.Theta.Indexed
