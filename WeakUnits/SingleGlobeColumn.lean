module
public import WeakUnits.GeneratingGlobeLimit

@[expose] public section

/-! # Reducing a single suspended column without changing its boundary -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}

open Pasting.Over.Fields (Record)
open Boundary (SpaceEdge)

variable (B : Reading (A.suspended.level x))

def atOnly : Map (assemble A (susp x) (fun _ => B)).cells.space B.cells.space :=
  ⟨fun z => z.item (0 : Fin 1),fun _ _ => rfl⟩

theorem two {u v : (A.key 1).space.obj n}
    (e : (A.adjacent 1 0).app u = (A.adjacent 1 0).app v) : u = v := by
  refine Record.ext (congrArg (fun z : A.Pair n => z.key) e) ?_
  intro i
  have h : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
    apply Or.imp (fun a => Fin.ext (show _ = 0 from a)) (fun a => Fin.ext (show _ = 1 from a)) (show i.val = 0 ∨ i.val = 1 by omega)
  rcases h with rfl|rfl
  · exact congrArg (fun z : A.Pair n => z.left) e
  exact congrArg (fun z : A.Pair n => z.right) e

theorem atOnly_one (n) : Function.Injective (@(atOnly B).app n) := by
  intro u v e
  have eq : u.item (0 : Fin 1) = v.item (0 : Fin 1) := e
  refine Record.ext (two (A := A) ?_) ?_
  · exact (u.fits (0 : Fin 1)).symm.trans ((congrArg B.cells.proj.app eq).trans (v.fits (0 : Fin 1)))
  intro i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact eq

theorem pick_fits {X Y : Type} {a b : X} {f : X → Y} {y : Y}
    (t : f a = y) (s : f b = y) (i : Nat) : f (if i = 0 then a else b) = y := by
  split <;> assumption

def pack (z : A.Pair n) : (A.key 1).space.obj n where
  key := z.key
  item i := if i.val = 0 then z.left else z.right
  fits i := pick_fits (f := (A.proj (pt C)).app) z.atLeft z.atRight i.val

theorem atOnly_onto (n) (v : B.cells.space.obj n) :
    ∃ u, (atOnly B).app u = v := by
  refine ⟨⟨pack (B.cells.proj.app v),fun _ => v,fun i => ?_⟩,rfl⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact Boundary.Pair.ext (A := A) rfl rfl

theorem read_only :
    (assemble A (susp x) (fun _ => B)).read.map.thenMap (atOnly B) = B.read.map := by
  apply Pasting.Map.ext
  intro n v
  apply congrArg B.read.map.app
  exact (Probes.action_eq E _ (W.step.unit (susp x))
    ((single (C.unit x)).trans (up_unit x)) v).trans (E.ident v)

theorem single_equiv (h : HEquiv (assemble A (susp x) (fun _ => B)).read.map) :
    HEquiv B.read.map := by
  rw [← read_only B]
  exact h.comp (.of_trivial (TrivialFibration.of_bijective (atOnly_one B) (atOnly_onto B)))

end Globes
end
end WeakUnits.Theta.Positive
