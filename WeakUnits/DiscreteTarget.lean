module
public import WeakUnits.FunctionFibrations
public import WeakUnits.DiscreteProjection

@[expose] public section

/-! # Testing vertical anodyne monomorphisms against arbitrary discrete spaces -/
namespace WeakUnits.Theta
open Site
namespace DiscreteTarget
open Pasting (Arrow Map Simp functions TrivialFibration)
variable {X Y : Simp} {D : Type} {n : Nat}

def point (p : Map X Y) : (functions X Y).obj 0 :=
  ⟨fun t => p.app t.1,fun u t => p.natural u t.1⟩

def bare (t : (functions X Y).obj 0) : Map X Y :=
  ⟨fun x => t.app (x,Arrow.drop _),fun u x => t.natural u (x,Arrow.drop _)⟩

def atPoint (x : X.obj 0) : Map (functions X Y) Y where
  app t := t.app (X.constant x _,Arrow.ident _)
  natural := by
    intro m n f t
    refine Eq.trans ?_ (t.natural f (X.constant x n,Arrow.ident n))
    exact congrArg (fun u => t.app (m := m) (u,f)) (X.constant_natural x f).symm

theorem rigid {a b : Map X (Pasting.discrete D)}
    (h : (functions X _).cls (point a) = (functions X _).cls (point b)) : a = b := by
  have k (x : X.obj 0) : a.app x = b.app x := by
    have w := (atPoint (Y := Pasting.discrete D) x).connected (Quotient.exact h)
    change a.app (X.constant x 0) = b.app (X.constant x 0) at w
    rw [X.constant_zero] at w
    exact w
  exact Map.ext fun x => (a.natural (Arrow.pick 0) x).symm.trans
    ((k _).trans (b.natural (Arrow.pick 0) x))

variable {f : Map X Y} (m : ∀ n, Function.Injective (@f.app n)) (v : VerticalTest f)
include m v

theorem extend (b : Map X (Pasting.discrete D)) :
    ∃ a, f.thenMap a = b := by
  obtain ⟨u⟩ := TrivialFibration.contracts (Pasting.Functions.trivial (Pasting.discrete_kan D) m v)
  exact ⟨bare (u.sectionMap.app (point b)),congrArg bare (u.right (point b))⟩

theorem unique {a b : Map Y (Pasting.discrete D)} (e : f.thenMap a = f.thenMap b) : a = b :=
  rigid (TrivialFibration.same (Pasting.Functions.trivial (Pasting.discrete_kan D) m v)
    (congrArg point e))
end DiscreteTarget
end WeakUnits.Theta
