module
public import WeakUnits.CanonicalChangeDiagram

@[expose] public section

/-! # A diagram lies in the equivalence components exactly when all its new edges do -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat}


namespace Thicken
open Collapse.Wreath

open Fold.Top (three)
variable {X : Pre (theta 3)} {Y : Pre (siteCat 3)} (q : Presents X Y)

open Boundary (under good column_mem)
open Pasting.ComponentsOf (saturated image_iff image_zero)

variable (S : Shape (theta 1)) (i : Fin S.len) (j : Fin (S.slot i).len)

abbrev outerColumn :=
  column ((raise 2).obj S) i
abbrev innerColumn :=
  up (C := theta 2) (column ((raise 1).obj (S.slot i)) j)

def position : (theta 3).hom three.high ((raise 2).obj S) :=
  mul (innerColumn S i j) (outerColumn S i)

theorem member : (site 3).has (position S i j) :=
  (site 3).comp (up_mem (W := site 2) (column_mem (site 1) ((raise 1).obj (S.slot i)) j))
    (column_mem (site 2) ((raise 2).obj S) i)

theorem original_test (k : SegalFibrant (Support.thetaSystem 3) X) (c : Fold.Complete three X)
    {m} (t : (X.obj ((raise 2).obj S)).obj m) :
    (X.act ((shrink 2).val S)).saturation.has t ↔
      ∀ i j, (X.act three.down).saturation.has ((X.act (position S i j)).app t) := by
  have h := compare_complete k.injective c
  have g := good k (site 3)
  have e := row_image (shrink 1) X S _ g (Pasting.discrete_kan Unit)
    (fun i => propagate g.next (g.tests.ends_kan (Pasting.discrete_kan Unit)) (descend h) (S.slot i)) t
  refine e.trans (forall_congr' fun i => ?_)
  have u := row_image (shrink 0) (under X) (S.slot i) _ g.next
    (g.tests.ends_kan (Pasting.discrete_kan Unit)) (fun _ => descend (descend h))
    ((X.act (outerColumn S i)).app t)
  refine u.trans (forall_congr' fun j => ?_)
  unfold position
  erw [← X.comp]
  rfl

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
