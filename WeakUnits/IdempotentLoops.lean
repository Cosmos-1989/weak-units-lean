module
public import WeakUnits.ChosenLoops

@[expose] public section

/-! # Idempotence and invertible translations recognize the marked diagonal of a triangle -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

open Blocks (pos place project padded origin entry grow)
variable {x y : Vtx S.len → Nat}

open Blocks (forgetFirst)
open Blocks.Shear (initial first last long)
open Pasting.Coordinates (joint)
variable {A} (k : Fibrant P) (c : Loops A)

namespace Pin
open Pasting (PartialMap SimpIso)
open Boundary (column_mem atColumn)
variable {a b d : (P.obj (pt C)).obj 0}

open Pasting.Over.Fields (Record)
variable {z : Points P S} {w : Points P D}

open Pasting.Translation (Test hold)
variable {r : C.Obj}

namespace Units
variable (U : ∀ a : Obj P, (Room P C.pt a a).obj 0) (δ : Separated P)

open Pasting.Translation (restricted reflects)

def Acts : Prop :=
  ∀ a r b, Test (left r a a b) (right r a a b) (result r a a b) ((move r a).app (U a)) ∧
    Test (right r b a a) (left r b a a) (result r b a a) ((move r a).app (U a))

def Idempotent : Prop :=
  ∀ a, ∃ t : (tri C.pt a a a).obj 0, On (marks U) ((left C.pt a a a).app t) ∧
    On (marks U) ((right C.pt a a a).app t) ∧ On (marks U) ((result C.pt a a a).app t)

variable (s : ∀ S, (Ran.ground P).Spinal S) (h : Acts U) (i : Idempotent U)

include s in
theorem reversed (a b d : Obj P) (r : C.Obj) :
    TrivialFibration (joint (right r a b d) (left r a b d)) :=
  TrivialFibration.seq (two a r b d s) (Pasting.Coordinates.swap _ _).trivial

include δ s h
theorem translates : Translates (marks U) := by
  intro a u e r b
  have w := congrArg (move r a).components ((on_iff U δ u).mp e).symm
  exact ⟨restricted (two a r a b s) _ ((h a r b).1.change w),
    restricted (reversed s b a a r) _ ((h a r b).2.change w)⟩

include i in
theorem triangle_loop (a : Obj P) (t : (tri C.pt a a a).obj 0) :
    (On (marks U) ((left C.pt a a a).app t) →
      (On (marks U) ((right C.pt a a a).app t) ↔ On (marks U) ((result C.pt a a a).app t))) ∧
    (On (marks U) ((right C.pt a a a).app t) →
      (On (marks U) ((left C.pt a a a).app t) ↔ On (marks U) ((result C.pt a a a).app t))) := by
  obtain ⟨z,l,q,w⟩ := i a
  have v := h a C.pt a
  rw [stationary] at v
  have e := (on_iff U δ _).mp l
  have f := (on_iff U δ _).mp q
  have g := (on_iff U δ _).mp w
  constructor
  · intro x
    rw [on_iff U δ,← f,on_iff U δ,← g]
    exact reflects (two a C.pt a a s) (U a) v.1 t z ((on_iff U δ _).mp x) e
  intro x
  rw [on_iff U δ,← e,on_iff U δ,← g]
  exact reflects (reversed s a a a C.pt) (U a) v.2 t z ((on_iff U δ _).mp x) f

end Units

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
