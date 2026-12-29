module
public import WeakUnits.ZeroHomComplex

@[expose] public section

/-! # Uniqueness on the nose of the action at the bottom of the recursion -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
open Rezk.Kan
open Ordinary (Relative RelFun)
open Tamsamani.Zero (Bij)
noncomputable section
namespace Ground
variable {A B D : Model 0}

open Ordinary (Change Zigzag DiagramInverses LocalizedInverses)
open Pasting (HEquiv)

open Pasting (Simp)

theorem out_rigid {S : Simp} {I : Type} {f g : Pasting.Map S (Pasting.discrete I)}
    (e : Pasting.Homotopic f g) : f = g := by
  have b (x : S.obj 0) : f.app x = g.app x :=
    (Pasting.onDiscrete (id : I → I)).connected (Quotient.exact (e.vertices x))
  exact Pasting.Map.ext fun x => (f.natural (Pasting.Arrow.pick 0) x).symm.trans
    ((b _).trans (g.natural (Pasting.Arrow.pick 0) x))

theorem rigid {X : Pre (theta 0)} {I : Type} {p q : Transform X (ground I)}
    (e : Related p q) : p = q := by
  apply Transform.ext
  intro x m t
  exact congrArg (fun f => Pasting.Map.app f (m := m) t)
    (out_rigid (I := I) (Row.at_entry (a := p) (b := q) e x))

theorem unique (f : Arrow A B) (u : Transform (display A).obj (display B).obj) :
    (display A).Represents (display B) f u ↔ u = send f :=
  ⟨fun h => rigid (I := carrier B) ((display A).unique (display B) h (represents f)),
    fun e => e.symm ▸ represents f⟩

theorem exactly (f : Arrow A B) (x : ((display A).lifts (display B) f).obj 0) :
    (display A).evaluate (display B) x = send f :=
  (unique f _).mp ((display A).represents (display B) (f := f) x)

theorem assignment_eq (M : Realized.Assigned display) (p : Realized.ByLabels M)
    (f : Arrow A B) : Realized.entry M f = send f :=
  (unique f _).mp (((display A).represents_iff (display B) f _).mpr (p f))

end Ground
end
end WeakUnits.Cells.Native.Globular
