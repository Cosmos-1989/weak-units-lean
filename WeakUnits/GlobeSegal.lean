module
public import WeakUnits.SingleGlobeColumn
public import WeakUnits.RectangularUnit
public import WeakUnits.PureSite

@[expose] public section

/-! # From tests on generating globes to the full spine conditions -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}

def Tests (d : Nat) {P : Space (site d)} {Z : Simp} (A : Boundary P Z)
    (R : (theta d).Obj → Prop) :=
  ∀ S, R S → HEquiv (limit d A S).read.map

theorem Joint.mono {B : Boundary P Z} {R T : C.Obj → Prop} (k : Joint B R)
    (h : ∀ x, T x → R x) : Joint B T :=
  fun p q => k (h _ p) (fun i => h _ (q i))

theorem point_trivial (U : Over Z) : TrivialFibration (point U).read.map :=
  TrivialFibration.of_bijective (fun _ _ _ e => e) (fun _ v => ⟨v,rfl⟩)

theorem on_all (d : Nat) {P : Space (site d)} {Z : Simp} (A : Boundary P Z)
    (k : Joint A (fun _ => True)) (h : Tests d A (fun _ => True)) :
    Rect.SpinalOn d A ∧ ∀ S, TrivialFibration (limit d A S).read.map := by
  induction d generalizing Z with
  | zero => exact ⟨trivial,fun S => point_trivial _⟩
  | succ d ih =>
    have v : Tests d A.suspended (fun _ => True) := fun x _ =>
      single_equiv (A := A) (x := x) (limit d A.suspended x) (h (susp x) trivial)
    obtain ⟨l,w⟩ := ih A.suspended k.suspend v
    have s (S : Shape (theta d)) : A.Spinal S :=
      spine_trivial (A := A) (S := S) (fun j => limit d A.suspended (S.slot j))
        (k.spine trivial trivial (fun _ => trivial)) (fun j => w (S.slot j)) (h S trivial)
    exact ⟨⟨s,fun _ => k.endpoints trivial trivial,l⟩,fun S =>
      assemble_trivial (A := A) (S := S) (fun j => limit d A.suspended (Shape.slot S j))
        (s S) (fun j => w (Shape.slot S j))⟩

open Rect (Pure pure_slot pure_block pure_globe)

theorem on_pure (d : Nat) {P : Space (site d)} {Z : Simp} (A : Boundary P Z)
    (k : Joint A (Pure d)) (h : Tests d A (Pure d)) :
    Rect.SpinalPure d A ∧ ∀ S, Pure d S → TrivialFibration (limit d A S).read.map := by
  induction d generalizing Z with
  | zero => exact ⟨trivial,fun S _ => point_trivial _⟩
  | succ d ih =>
    have v : Tests d A.suspended (Pure d) := fun x p =>
      single_equiv (A := A) (x := x) (limit d A.suspended x) (h (susp x) (pure_block p 1))
    obtain ⟨l,w⟩ := ih A.suspended (Joint.mono (@Joint.suspend _ _ _ _ _ _ k) (fun _ p => pure_block p 1)) v
    have t : Pure (d+1) (pt (theta d)) := pure_globe _ _ (Disks.point (d+1))
    have s (S : Shape (theta d)) (p : Pure (d+1) S) : A.Spinal S :=
      spine_trivial (A := A) (S := S) (fun j => limit d A.suspended (S.slot j))
        (k.spine t p (fun j => pure_block (pure_slot p j) 1))
        (fun j => w _ (pure_slot p j)) (h S p)
    exact ⟨⟨s,fun _ p => k.endpoints t (pure_block p 1),l⟩,fun S p =>
      assemble_trivial (A := A) (S := S) (fun j => limit d A.suspended (Shape.slot S j))
        (s S p) (fun j => w _ (pure_slot p j))⟩

end Globes
end
end WeakUnits.Theta.Positive
