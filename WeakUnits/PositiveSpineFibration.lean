module
public import WeakUnits.SpineProbes
public import WeakUnits.KanEquivalence

@[expose] public section

/-! # Fibrations to the Segal spine for arbitrary injectively fibrant positive diagrams -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

noncomputable section
namespace Probes.Spine
open Boundary
open Pasting.Over.Fields (Record)
variable {S B : Shape C} {E : Space W.step}

theorem agreement (E : Space W.step) (S : Shape C) :
    Agree (D := cut S) (part S) W.step (P := E) (item E S) := by
  intro n B z i j f g h k e
  rcases Nat.eq_zero_or_pos B.len with d | d
  · obtain rfl := empty d
    exact (read_vertex z i f h).trans ((congrArg (fun p => z.key.item (place p)) e).trans
      (read_vertex z j g k).symm)
  cases i with
  | inl _ => exact (no_positive f h.1 d).elim
  | inr i =>
    cases j with
    | inl _ => exact (no_positive g k.1 d).elim
    | inr j =>
      obtain rfl : i = j := same_column h.1 k.1 d e
      obtain rfl := column_mono i (f := f) (g := g) e
      rfl

theorem kan (k : Fibrant E) (S : Shape C) :
    KanFibration ((Ran.ground E).spine S).map :=
  overlaps (P := E) (K := Bars E S) (D := cut S) (part S) (member W S) _ (item E S) k
    joint (agreement E S) (fun _ i => by cases i <;> rfl)

theorem trivial (k : Fibrant E) (S : Shape C) (h : HEquiv ((Ran.ground E).spine S).map) :
    (Ran.ground E).Spinal S :=
  KanFibration.of_equivalence (kan k S) h

end Probes.Spine
end

end Positive
end WeakUnits.Theta
