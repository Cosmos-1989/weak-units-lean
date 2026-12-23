module
public import WeakUnits.AcyclicResolution
public import WeakUnits.ConstantPathFibres

@[expose] public section

/-! # Iterated truncation tests using strict Kan path fibres -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

open Arc (fibre atEnd)

def Level : Nat → Simp → Prop
  | 0, X => Truncated X
  | n+1, X => ∀ x y : X.obj 0, Level n (between x y)

theorem level_zero : Level 0 X ↔ Truncated X := Iff.rfl

theorem level_one : Level 1 X ↔ Bar.Diagram.Base.OneType X := Iff.rfl

theorem Level.pull (a : KanObject X) (b : KanObject Y) (e : HEquiv p)
    (u : Level n Y) : Level n X := by
  induction n generalizing X Y with
  | zero => exact Truncated.pull a e u
  | succ n ih =>
    intro x y
    exact ih (between_kan a x y) (between_kan b _ _) (between_equiv a b e x y) (u _ _)

theorem Level.iff (a : KanObject X) (b : KanObject Y) (e : HEquiv p) :
    Level n X ↔ Level n Y := by
  refine ⟨?_,Level.pull a b e⟩
  obtain ⟨g,l,r⟩ := e
  exact Level.pull (p := g) b a ⟨_,r,l⟩

theorem Level.of_resolution (a : Acyclic X) (t : KanFibration p) (v : KanObject Y)
    (u : Level (n+1) Y) (y : Y.obj 0) : Level n (fibre p y).toSimp := by
  obtain ⟨x⟩ := a.point
  obtain ⟨_,e⟩ := path_model a t v x y
  exact Level.pull (Over.kan p t y) (between_kan v _ _) e (u _ _)

theorem Level.of_trivial (t : TrivialFibration p) (v : KanObject Y) (u : Level n Y) :
    Level n X :=
  Level.pull (KanFibration.domain t.kan v) v (.of_trivial t) u

end WeakUnits.Pasting.Fillers
