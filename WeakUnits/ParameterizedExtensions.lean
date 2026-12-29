module
public import WeakUnits.NaturalPaths
public import WeakUnits.IndexedParameters

@[expose] public section

/-! # The equations defining the simplicial set of extensions as maps out of a prism -/

namespace WeakUnits.Theta.Indexed.Parameters
open Pasting
open Pasting.Arc (border across)
open Pasting.Cylinder (const)
variable {X Y : Simp} {n m : Nat}

abbrev prism (n : Nat) := times (simplex 1) (simplex n)

def endFace (i : Fin 2) (n : Nat) : Map (simplex n) (prism n) :=
  ⟨fun v => (const i _,v),fun _ _ => rfl⟩

def frozen (x : X.obj 0) (n : Nat) : Map (simplex n) X :=
  ⟨fun _ => X.constant x _,fun v _ => (X.constant_natural x v).symm⟩

def alongEdge (g : Y.obj 1) (n : Nat) : Map (prism n) Y :=
  ⟨fun z => Y.act z.1 g,fun u z => (Y.comp u z.1 g).symm⟩

theorem test (p : Map X Y) (e : Fin 2 → X.obj 0) (g : Y.obj 1) (q : Map (prism n) X) :
    (Fillers.solutions p (border e) (across g)).has (m := n) q ↔
    (∀ j, (endFace j n).thenMap q = frozen (e j) n) ∧ q.thenMap p = alongEdge g n := by
  constructor
  · intro w
    refine ⟨?_, Map.ext fun t => (w t.1 t.2).2⟩
    intro j
    have a : j = 0 ∨ j = 1 := by omega
    rcases a with rfl|rfl
    · exact Map.ext fun v => (w _ v).1 (.inl rfl)
    exact Map.ext fun v => (w _ v).1 (.inr rfl)
  rintro ⟨a,b⟩ m u v
  refine ⟨?_,congrArg (fun f : Map (prism n) Y => f.app (u,v)) b⟩
  rintro (rfl|rfl)
  · exact congrArg (fun f : Map (simplex n) X => f.app v) (a 0)
  exact congrArg (fun f : Map (simplex n) X => f.app v) (a 1)

end WeakUnits.Theta.Indexed.Parameters
