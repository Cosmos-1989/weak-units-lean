module
public import WeakUnits.EvaluatedFamilies

@[expose] public section

/-! # Endpoint evaluations and forgetting occurrence names -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison
variable {Y : Pre (siteCat 2)}

variable {G K L : U.Ends → Type}

namespace Values
variable (v : Values U Y)

variable (a : Domain G) (f : v.Assignment G) (w : a.terms.New)

theorem forget_marks (D : Widths U) (h : Seamless (readDisk w.val))
    (r : (v.problem a.marked (v.mark f)).Ready (a.lift D w)) :
    (v.problem a f).Ready w := by
  apply Wiring.Address.descend D a.closed a.generators (v.maps a f) w h
  change a.marked.terms.Ready (v.maps a.marked (v.mark f)) (a.lift D w) at r
  rw [v.marked_maps] at r
  exact r

abbrev coreEnds (j : Fin 2) :=
  (select Y ((v.problem a f).roots w)).app ((v.problem a f).faces w j)

abbrev lowEnds (j : Fin 2) :=
  (select Y ((v.problem a f).globes w).old).app (v.coreEnds a f w j)

theorem low_at (j : Fin 2) {X} (s : (pureNerve (two G)).obj X) (h : (Base G).has s) :
    (v.lowEnds a f w j).val s h =
      (v.images j).val ((Subst.rename (f j)).nerve.app s) trivial := rfl

theorem move_end (b : Domain K) (t : v.Assignment K) (z : b.terms.New) (u : Subst G K) (j : Fin 2) :
    v.lowEnds b t z j = move u (v.lowEnds a f w j) := by
  apply Site.Label.ext
  intro X s h
  have k := ((on_skeleton _).mp h).2
  apply (v.images j).congr
  rw [← (Subst.rename (t j)).lower_eq s k,
    ← (Subst.rename (f j)).lower_eq (back u s h) k]
  exact (Subst.lower_twice G _ s k).symm

theorem input_end (g : (space ((v.problem a f).base w) Y).obj 1)
    (h : (v.problem a f).Input w g) (j : Fin 2) :
    v.lowEnds a f w j = atEnd (select Y ((v.problem a f).globes w).old |>.app g) j :=
  congrArg (select Y ((v.problem a f).globes w).old).app (h j)

end Values

end Comparison

end
end WeakUnits.Cells.Plane
