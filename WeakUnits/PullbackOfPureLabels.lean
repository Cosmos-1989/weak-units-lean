module
public import WeakUnits.MatchedPureLabels

@[expose] public section

/-! # Realized precomposition induces the pullback of the specified pure label -/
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


theorem InducesLabel.pre (k : Outer.CompleteSegal X)
    {w : AtThree.FullLabels B Z} {f : Transform (real B) X}
    (l : InducesLabel u w f) (b : p.Unital) :
    InducesLabel u ((on₄ p).seq w) ((FourNerve.action b).thenMap f) := by
  let v := Classified.restricted (PureSquare.readMap ((FourNerve.action b).thenMap f)) u
  have i : InducesLabel u v ((FourNerve.action b).thenMap f) := rfl
  have e : Over u u (Transform.id X) (Transform.id Z) := by
    unfold Over
    apply congrArg (fun g => ((restrictPure X).maps Z).cls (Transform.plain g))
    apply Transform.ext
    rintro (_|x) n t
    · cases t
    rfl
  exact (PureSquare.natural_iff k e i l b).mpr rfl

theorem InducesLabel.span (k : Outer.CompleteSegal X)
    {C : Four.{0}} {w : AtThree.FullLabels B Z} {f : Transform (real A) X}
    {g : Transform (real B) X} {p : StrictMap C A} {q : StrictMap C B}
    (l : InducesLabel u v f) (m : InducesLabel u w g) (b : p.Unital) (d : q.Unital)
    (e : (chartSpace C Z).cls ((on₄ p).seq v) = (chartSpace C Z).cls ((on₄ q).seq w)) :
    Related ((FourNerve.action b).thenMap f) ((FourNerve.action d).thenMap g) :=
  InducesLabel.unique k (l.pre k b) ((m.pre k d).trans e.symm)

end
end WeakUnits.Theta.Indexed
