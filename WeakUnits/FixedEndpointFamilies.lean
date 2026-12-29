module
public import WeakUnits.ParameterizedExtensions
public import WeakUnits.NestedPaths

@[expose] public section

/-! # Homotopies parametrized by any simplicial set with both endpoints held fixed -/

namespace WeakUnits.Theta.Indexed.Parameters
open Pasting
open Pasting.Arc (border)
open Pasting.Cylinder (const)
open Pasting.Fillers
variable {X Y K L : Simp} {m n : Nat}

abbrev fixed (e : Fin 2 → X.obj 0) := FixedMaps.maps (border e)

def atParam (K : Simp) (j : Fin 2) : Map K (times (simplex 1) K) :=
  ⟨fun t => (const j _,t),fun _ _ => rfl⟩

def steady (K : Simp) (x : X.obj 0) : Map K X :=
  ⟨fun _ => X.constant x _,fun v _ => (X.constant_natural x v).symm⟩

def Ends (e : Fin 2 → X.obj 0) (p : Map (times (simplex 1) K) X) : Prop :=
  ∀ j, (atParam K j).thenMap p = steady K (e j)

def flatten {e : Fin 2 → X.obj 0} (q : Map K (fixed e)) :
    Map (times (simplex 1) K) X where
  app u := (q.app u.2).val.app (u.1,Arrow.ident _)
  natural {m _} v u :=
    (congrArg (fun b : (fixed e).obj m =>
        b.val.app (m := m) (v.comp u.1,Arrow.ident _)) (q.natural v u.2)).trans
      ((q.app u.2).val.natural v (u.1,Arrow.ident _))

theorem fixed_at {e : Fin 2 → X.obj 0} (q : Map K (fixed e)) : Ends e (flatten q) := by
  intro j
  have a : j = 0 ∨ j = 1 := by omega
  rcases a with rfl|rfl
  · exact Map.ext fun t => ((q.app t).property _ (Arrow.ident _)).1 (.inl rfl)
  exact Map.ext fun t => ((q.app t).property _ (Arrow.ident _)).1 (.inr rfl)

def enclose {e : Fin 2 → X.obj 0} (p : Map (times (simplex 1) K) X) (h : Ends e p) :
    Map K (fixed e) where
  app t := ⟨{
    app := fun z => p.app (z.1,K.act z.2 t)
    natural := fun u z => (congrArg (fun w => p.app (u.comp z.1,w))
      (K.comp u z.2 t).symm).trans (p.natural u (z.1,K.act z.2 t)) },
    fun s v => ⟨by
      rintro (rfl|rfl)
      · exact congrArg (fun f : Map K X => f.app (K.act v t)) (h 0)
      exact congrArg (fun f : Map K X => f.app (K.act v t)) (h 1),rfl⟩⟩
  natural u t := Subtype.ext (Map.ext fun z => congrArg
    (fun w => p.app (z.1,w)) (K.comp z.2 u t))

end WeakUnits.Theta.Indexed.Parameters
