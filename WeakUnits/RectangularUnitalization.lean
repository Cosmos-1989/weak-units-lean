module
public import WeakUnits.RectangularUnits

@[expose] public section

/-! # Unitalization and completion of a rectangular nonunital Segal object with discrete objects -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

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

open Unital.Extension.Pin (Inner inner family)
open Outer (CompleteSegal)
open Pasting (discrete)
open Row (level)
variable {R : Space (lattice C)} {I : Type} (B : Objects R (discrete I))

namespace Rows
open Pasting (Sub)
open Pasting.ComponentsOf (Closed cut)
open Unital.Extension (node)
open Unital.Extension.Pin
variable {u v w : I}

open Pasting.Translation (hold Faces hold_apply)
variable (rows : KanRows R) (g : Segal R)

variable (e : Candidate B) (h : UnitLaws B e)

section
include rows g h

theorem idempotence (a : Obj (rectified R)) : Units.Self (pushUnit B e) a :=
  (h.idem _).map (square B rows g C.pt) (.of_eq (hold_fixed B e a))
    (.of_eq (hold_fixed B e a)) (.of_eq (hold_fixed B e a))

theorem compose_left (a : Obj (rectified R)) (r : C.Obj) (b : Obj (rectified R)) :
    Units.Left (pushUnit B e) a r b := by
  obtain ⟨K,l,w,u,v,d⟩ := h.left (name B a) r (name B b)
  exact ⟨K,l.thenMap (toRoom B a b r),w.thenMap (toRoom B a b r),
    u.comp (toRoom_equiv B a b r),v.comp (toRoom_equiv B a b r),
    d.map (square B rows g r) (.of_eq (hold_move B e a r K))
      (.of_eq (pinned B a b l)) (.of_eq (pinned B a b w))⟩

theorem compose_right (a : Obj (rectified R)) (r : C.Obj) (b : Obj (rectified R)) :
    Units.Right (pushUnit B e) a r b := by
  obtain ⟨K,l,w,u,v,d⟩ := h.right (name B a) r (name B b)
  exact ⟨K,l.thenMap (toRoom B b a r),w.thenMap (toRoom B b a r),
    u.comp (toRoom_equiv B b a r),v.comp (toRoom_equiv B b a r),
    d.map (square B rows g r) (.of_eq (pinned B b a l))
      (.of_eq (hold_move B e a r K)) (.of_eq (pinned B b a w))⟩

theorem quasi : Quasi (Units.marks (pushUnit B e)) :=
  Units.of_witnesses _ (separated_of_iso (root B)) (replace_spine B rows g)
    (idempotence B rows g e h)
    (fun a r b => ⟨compose_left B rows g e h a r b,compose_right B rows g e h a r b⟩)

end

theorem unitalization {R : Space (lattice (theta n))} (B : Objects R (discrete I))
    (rows : KanRows R) (g : Segal R) (e : Candidate B) (h : UnitLaws B e)
    (l : CompleteSegal (rowAt R 1)) :
    ∃ v : Mor (rectified R) (restrict (Unital.outer (theta n))
      (completed (Units.marks (pushUnit B e)))), Realizes (Units.marks (pushUnit B e)) v :=
  Unital.Extension.Pin.extend (fibrant _ (Ran.replaced rows)) (quasi B rows g e h)
    (inner_replacement B rows l)

end Rows

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
