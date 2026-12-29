module
public import WeakUnits.DirectGlobeLabels

@[expose] public section

/-! # Strict naturality at a given map of four-dimensional sources -/

namespace WeakUnits.Theta.Direct
open WeakUnits.Cells
open Collapse.Wreath (susp)
variable {U V : Four.{0}} {P Q : Pre (theta 4)}

def ThetaAction (l : Theta.Direct.GlobeLabels U P) (r : Theta.Direct.GlobeLabels V Q)
    (u : StrictMap U V) (f : Transform P Q) :=
  (∀ x : U.O, (f.val (theta 4).pt).app (l.l₀ .unit x) = r.l₀ .unit (u.obj x)) ∧
  (∀ b x, (f.val (susp (theta 3).pt)).app (l.l₁ b x).val = (r.l₁ _ (u.one.val b x)).val) ∧
  (∀ b x, (f.val (susp (susp (theta 2).pt))).app (l.l₂ b x).val.val =
    (r.l₂ _ (u.two.val b x)).val.val) ∧
  (∀ b x, (f.val (susp (susp (susp (theta 1).pt)))).app (l.l₃ b x).val.val.val =
    (r.l₃ _ (u.three.val b x)).val.val.val) ∧
  ∀ b x, (f.val (susp (susp (susp (susp (theta 0).pt))))).app (l.l₄ b x).val.val.val.val =
    (r.l₄ _ (u.four.val b x)).val.val.val.val

end WeakUnits.Theta.Direct
