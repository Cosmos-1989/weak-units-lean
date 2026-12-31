module
public import WeakUnits.GridOnOrdinals
public import WeakUnits.SegalTransfer

@[expose] public section

/-! # The usual Segal condition on the outer space of a multisimplicial object -/
namespace WeakUnits.Theta.Positive.Rect.Direct
open Site Strings
open Pasting (Arrow Map HEquiv WeakMap)
open Multi Prolong Prolong.Full Prolong.Full.InnerIndex
noncomputable section
variable {C : Cat} {Y : Pre (delta C)} {n : Nat}
open Outer.Axes (line segal_line)

def axisCounit (Y : Pre (delta C)) :
    Transform (line (C := base) (recover (atIndex Y C.pt))) (outerSpace Y) :=
  (εfull (atIndex Y C.pt)).pull ordinals.i

theorem outer_segal (k : Regular Y) :
    SegalFibrant (Support.thetaSystem 1) (outerSpace Y) := by
  have g := segal_line (n := 0) (outer_recovered k)
  exact Boundary.Core.segal (Boundary.good g (site 1))
    (Pasting.discrete_kan _) (outer_injective k.injective) (axisCounit Y)
    (fun t => (outer_regular k).counit (t.len,()))

theorem outer_axis (Y : Pre (delta C)) :
    Theta.Direct.Axis (C := theta 0) (outerSpace Y) ↔ Complete Y := by
  rfl

end
end WeakUnits.Theta.Positive.Rect.Direct
