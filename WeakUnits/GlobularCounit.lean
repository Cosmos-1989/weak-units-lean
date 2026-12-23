module
public import WeakUnits.StraightExtension
public import WeakUnits.RowCounit

@[expose] public section

/-! # Recovery of rectangular diagrams with a homotopy constant zero row -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Fixed

open Unital.Ordinal (atVertex)
variable {R Q : Space (lattice C)}

open Unital.Extension (atPoint fromPoint node pointed by_comp)
open Ran.Strict (lift right one restrictTo)
variable {P : Space (Unital.outer C)}

open Unital.Extension.Pin (strings graphMap graphEquiv)
variable (k : Fibrant R) (h : Globular R) (g : Segal R)

include k h g

theorem straighten_spinal (S : Shape C) : HEquiv ((boundary (obj R)).spine S).map := by
  apply spine_of_collect (objects R) S _ (endpoint_fibration (fibrant_obj k))
  exact ((compare_weak k h S).comp
    (restriction_equiv (idC C) S (Ran.value (index C) (obj R) S))).comp
      (intervals_equiv_of (objects R) S (kan_rows k) (fibrant_obj k) (segal k h g))

theorem straight_counit : Mor.Weak (ε (obj R)) := by
  rintro ⟨a,t⟩
  apply HEquiv.cancel_right (segal k h g a t)
  rw [← spine_square (objects R) a t]
  exact (straighten_spinal k h g _).comp (.of_iso (frame (objects R) a t))

theorem recovered : Mor.Weak (ε R) := by
  intro x
  apply HEquiv.cancel_left (HEquiv.of_iso (iso R ((index C).obj x)))
  change HEquiv ((((back R).pull (index C)).seq (ε R)).val x)
  rw [from_label]
  exact (straight_counit k h g x).comp (forget_weak k h x)

theorem spinal (S : Shape C) : (boundary R).Spinal S := by
  have e : (back R).Weak := fun S => HEquiv.of_iso (iso R S)
  have f : Fibrant (extended R) := fibrant R k
  have b := ((straighten_spinal k h g S).comp (.of_iso (strings _ _))).comp
    (graphEquiv (fibrant_obj k) f e S)
  have q : (((boundary (obj R)).spine S).map.thenMap (strings _ S).to).thenMap
      (graphMap (back R) S).map =
      (((back R).val S).thenMap ((boundary R).spine S).map).thenMap (strings _ S).to :=
    Map.ext fun _ => Pasting.StringDiagram.Entry.ext (fun _ => (back R).natural _ _ _)
      (fun _ => (back R).natural _ _ _)
  rw [q] at b
  intro K U V i
  exact Probes.Spine.trivial f S (HEquiv.cancel_left (e S)
    (HEquiv.cancel_right (.of_iso (strings (extended R) S)) b)) i

end Fixed

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
