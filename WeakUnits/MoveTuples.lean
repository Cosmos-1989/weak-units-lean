module
public import WeakUnits.TupleTracks

@[expose] public section

/-! # Changing a chosen tuple within its components -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)

namespace Tuple
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp move_natural)
open Pasting (discrete)
open Cartesian (prod)
variable {Y Z : Pre (delta C)} {A B L : Pre C} {a b d : Nat}


open Prolong (lattice)
open Prolong.Full (rows)
open Prolong.Fixed (vertices_kan)
open Pasting.Families (pi)

variable {z : Points Y a} {u : Points Z a}

theorem shift (k : InjectiveFibrant Y) {s t : Points Y a}
    (h : ∀ j, (Y.obj (0,C.pt)).cls (s j) = (Y.obj (0,C.pt)).cls (t j)) :
    ∃ f : Transform (fibre Y s) (fibre Y t), ∀ x, HEquiv (f.val x) := by
  have e (j) := Pasting.Families.lift_eq (object_kan k _) (h j)
  let v := fun j => (e j).choose
  have l : endsAt Y v 0 = s := funext fun j => (e j).choose_spec.1
  have r : endsAt Y v 1 = t := funext fun j => (e j).choose_spec.2
  rw [← l,← r]
  exact Row.span (arrive Y v 0) (arrive Y v 1) (arrive_equiv Y v k 0)
    (arrive_equiv Y v k 1) (injective k _)

theorem cover (k : InjectiveFibrant Y) (l : InjectiveFibrant Z)
    (p : Transform Y Z) (w : ∀ t, HEquiv (p.val t)) (u : Points Z a) :
    ∃ z : Points Y a, ∃ f : Transform (fibre Y z) (fibre Z u), ∀ t, HEquiv (f.val t) := by
  have e (i) := (w (0,C.pt)).onto (u i)
  let z := fun i => (e i).choose
  obtain ⟨f,v⟩ := shift l (s := send p z) (t := u) (fun i => (e i).choose_spec)
  exact ⟨z,(induced p z).thenMap f,fun t => (induced_equiv p k l w z t).comp (v t)⟩

end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
