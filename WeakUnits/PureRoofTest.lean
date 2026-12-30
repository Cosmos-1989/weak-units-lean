module
public import WeakUnits.StrictRoofEquivalence

@[expose] public section

/-! # Testing a common refinement on the pure labelled nerve -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open FourNerve
noncomputable section
variable {A B D : Four.{0}} {X : Pre (theta 4)} {Z : Pre (siteCat 4)}
    {u : Presents X Z} {v : AtThree.FullLabels A Z} {w : AtThree.FullLabels B Z}
    {f : Transform (real A) X} {g : Transform (real B) X}
    {p : StrictMap D A} {q : StrictMap D B}

theorem InducesLabel.span_iff (k : Outer.CompleteSegal X)
    (l : InducesLabel u v f) (m : InducesLabel u w g) (b : p.Unital) (d : q.Unital) :
    Related ((FourNerve.action b).thenMap f) ((FourNerve.action d).thenMap g) ↔
    (chartSpace D Z).cls ((on₄ p).seq v) = (chartSpace D Z).cls ((on₄ q).seq w) := by
  have e : Over u u (Transform.id X) (Transform.id Z) := by
    unfold Over
    apply congrArg (fun a => ((restrictPure X).maps Z).cls (Transform.plain a))
    apply Transform.ext
    rintro (_|x) n t
    · cases t
    rfl
  exact (PureSquare.natural_iff k e (l.pre k b) m d).symm

theorem strict_label_iff {u : Presents (real A) Z} (m : InducesLabel u v (Transform.id (real A)))
    (b : p.Unital) {r : StrictMap D A} (c : r.Unital) :
    Related (FourNerve.action b) (FourNerve.action c) ↔
    (chartSpace D Z).cls ((on₄ p).seq v) = (chartSpace D Z).cls ((on₄ r).seq v) :=
  InducesLabel.span_iff (is_complete A) m m b c

end
end WeakUnits.Theta.Indexed
