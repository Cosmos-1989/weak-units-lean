module
public import WeakUnits.ThetaTestShapes

@[expose] public section

/-! # Completeness on every suspension of the horizontal simplex category -/

namespace WeakUnits.Theta.Direct
open Site Pasting
noncomputable section
variable {C : Cat} {n : Nat}
open Strings Collapse.Wreath
variable {X : Pre (wreath C)} {m : Nat}

def axisLast (i j : Nat) (h : i ≤ j) : Arrow 1 j := endpoints i j h (Nat.le_refl j)

def face (X : Pre (wreath C)) (f : Arrow m n) :
    Map (X.obj (horizontal C n)) (X.obj (horizontal C m)) :=
  X.act (lift (horizontal C m) f)

/-- Degeneracies form a union of components up to homotopy.
The middle edge of a two-out-of-six diagram belongs to that union. -/
def Axis (X : Pre (wreath C)) : Prop :=
  let d := face X (Graph.collapse 1)
  IdentityFamilies d (face X (Arrow.pick (0 : Fin 2))) ∧
  ∀ t : (X.obj (horizontal C 3)).obj 0,
    Meets d ((face X (endpoints 0 2 (Nat.le.step (Nat.le_succ 0)) (Nat.le_succ _))).app t) →
    Meets d ((face X (axisLast 1 3 (Nat.le.step (Nat.le_succ _)))).app t) →
    Meets d ((face X (endpoints 1 2 (Nat.le_succ _) (Nat.le_succ _))).app t)

def inner (X : Pre (wreath C)) : Pre C where
  obj x := X.obj (susp x)
  act f := X.act (up f)
  ident {x _} t := by rw [up_unit]; exact X.ident t
  comp f g t := (X.comp _ _ t).trans (congrArg (fun v => (X.act v).app t) (up_mul f g))

def Axes : (n : Nat) → Pre (theta n) → Prop
  | 0, _ => True
  | n+1, T => Axis (C := theta n) T ∧ Axes n (inner T)

open Positive Positive.Rect
open Positive.Rect.Prolong.Full (sample axis_iff)

theorem face_eq (X : Pre (wreath C)) (f : Arrow m n) :
    face X f = Rect.Direct.along (sample X) C.pt f :=
  congrArg (fun g => X.act (x := horizontal C m) (y := horizontal C n) g)
    (horizontal_ext rfl)

theorem axis_eq (X : Pre (wreath C)) : Axis X ↔ Rect.Direct.Complete (sample X) := by
  unfold Axis
  simp only [face_eq]
  rfl

theorem axes_iff {Z : Simp} {T : Pre (theta n)}
    {A : Boundary (restrict (site n) T) Z} (g : A.Good (Support.thetaSystem n)) :
    Axes n T ↔ Outer.Total n T A := by
  induction n generalizing Z with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Axes,Outer.Total]
    exact and_congr ((axis_eq (C := theta n) T).trans (Rect.Direct.complete_iff.trans
      (axis_iff g))) (ih g.next)

theorem complete_iff (T : Pre (theta n)) :
    Segal T ∧ Axes n T ↔ Outer.CompleteSegal T := by
  rw [segal_iff]
  exact ⟨fun h => ⟨h.1,(axes_iff (Boundary.good h.1 (site n))).mp h.2⟩,
    fun h => ⟨h.fibrant,(axes_iff (Boundary.good h.fibrant (site n))).mpr h.complete⟩⟩

end
end WeakUnits.Theta.Direct
