module
public import WeakUnits.DensityPoint
public import WeakUnits.PureShapes

@[expose] public section

/-! # Derived right extension in all dimensions under the recursive Segal lifting tests -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

open Pasting (Over)
open Pasting.Over.Fields Boundary
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z)

/-- At a specified shape, use the outer Segal test here and on the
rectangles, and repeat on each suspended column with its two boundary
maps. The extra Kan condition lets the vertices vary simultaneously. -/
def SpinalAt : ∀ (n : Nat) {P : Space (site n)} {Z : Simp},
    Boundary P Z → (theta n).Obj → Prop
  | 0, _, _, _, _ => True
  | n+1, _, _, A, S =>
      Boundary.Spinal A S ∧
      (∀ m t, Boundary.Spinal A (block m ((rho n).obj t))) ∧
      (∀ t, Pasting.KanFibration (Boundary.endpoint A ((rho n).obj t))) ∧
      ∀ j, SpinalAt n (Boundary.suspended A) (Shape.slot S j)

theorem rectangular_density (n : Nat) {P : Space (site n)} {Z : Simp}
    (A : Boundary P Z) (S : (theta n).Obj) (g : SpinalAt n A S) :
    A.Dense (rho n) S := by
  induction n generalizing Z with
  | zero => exact dense_point A S
  | succ n ih =>
    exact dense_next A (rho n) S (vertexContraction n) g.1 g.2.1 g.2.2.1
      (fun j => ih _ _ (g.2.2.2 j))

def SpinalOn : ∀ (n : Nat) {P : Space (site n)} {Z : Simp},
    Boundary P Z → Prop
  | 0, _, _, _ => True
  | n+1, _, _, A => (∀ S, Boundary.Spinal A S) ∧
      (∀ x, Pasting.KanFibration (Boundary.endpoint A x)) ∧
      SpinalOn n (Boundary.suspended A)

def SpinalPure : ∀ (n : Nat) {P : Space (site n)} {Z : Simp},
    Boundary P Z → Prop
  | 0, _, _, _ => True
  | n+1, _, _, A => (∀ S, Pure (n+1) S → Boundary.Spinal A S) ∧
      (∀ x, Pure n x → Pasting.KanFibration (Boundary.endpoint A x)) ∧
      SpinalPure n (Boundary.suspended A)

theorem pure_slot {S : Shape (theta n)} (p : Pure (n+1) S) (j : Fin S.len) :
    Pure n (S.slot j) := by
  obtain ⟨d,h⟩ := p
  refine ⟨d-1,fun e w => ?_⟩
  have := h (e+1) (.inr ⟨j,e,w,rfl⟩)
  omega

theorem on_all (n : Nat) {P : Space (site n)} {Z : Simp}
    (A : Boundary P Z) (g : SpinalOn n A) (S : (theta n).Obj) :
    A.Dense (rho n) S := by
  induction n generalizing Z with
  | zero => exact dense_point A S
  | succ n ih =>
    exact dense_next A (rho n) S (vertexContraction n) (g.1 S) (fun _ _ => g.1 _)
      (fun _ => g.2.1 _) (fun _ => ih _ g.2.2 _)

theorem on_pure (n : Nat) {P : Space (site n)} {Z : Simp}
    (A : Boundary P Z) (g : SpinalPure n A) (S : (theta n).Obj) (p : Pure n S) :
    A.Dense (rho n) S := by
  induction n generalizing Z with
  | zero => exact dense_point A S
  | succ n ih =>
    exact dense_next A (rho n) S (vertexContraction n) (g.1 S p)
      (fun m t => g.1 _ (pure_block (pure n t) m)) (fun t => g.2.1 _ (pure n t))
      (fun j => ih _ g.2.2 _ (pure_slot p j))

end
end Rect
end Positive
end WeakUnits.Theta
