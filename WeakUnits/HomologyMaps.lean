module
public import WeakUnits.FirstHomology

@[expose] public section

/-! # Functoriality of integral first homology and pullback of cocycles -/

namespace WeakUnits.Pasting.Integral
open Theta.Strings (endpoints triangle arrow_ext)
open Cylinder (const)
variable {X Y Z : Simp} {A B : Type}

open Integral.Sum

def Cycle.image (a : Cycle X) (f : Map X Y) : Cycle Y where
  chain := map f.app a.chain
  closed g := by
    rw [mapped]
    refine Eq.trans ?_ (a.closed (fun x => g (f.app x)))
    exact congrArg (fun k => eval k a.chain) (funext fun e => by simp only [d₀,f.natural])

theorem Related.image {a b : Cycle X} (h : Related a b) (f : Map X Y) :
    Related (a.image f) (b.image f) := by
  obtain ⟨t,h⟩ := h
  refine ⟨map f.app t,fun g => ?_⟩
  simp only [Cycle.image,mapped]
  rw [h]
  exact congrArg (fun k => eval k t) (funext fun e => by simp only [d₁,f.natural])

def push (f : Map X Y) : H₁ X → H₁ Y :=
  Quotient.lift (fun a => cls (a.image f)) (fun _ _ h => equal.mpr (Related.image h f))

theorem push_class (f : Map X Y) (a : Cycle X) :
    push f (cls a) = cls (a.image f) := rfl

theorem push_zero (f : Map X Y) : push f 0 = 0 := rfl

theorem push_id (u : H₁ X) : push (identity X) u = u := by
  refine Quotient.inductionOn u ?_
  intro a
  apply equal.mpr
  refine ⟨.zero,fun g => ?_⟩
  simp only [Cycle.image,mapped,identity,id,eval,Int.sub_self]

theorem push_seq (f : Map X Y) (g : Map Y Z) (u : H₁ X) :
    push (f.thenMap g) u = push g (push f u) := by
  refine Quotient.inductionOn u ?_
  intro a
  apply equal.mpr
  refine ⟨.zero,fun h => ?_⟩
  simp only [Cycle.image,mapped,Map.thenMap,eval,Int.sub_self]

def Cocycle.pull (g : Cocycle Y) (f : Map X Y) : Cocycle X where
  value e := g.value (f.app e)
  closed t := by simpa only [d₁,f.natural] using g.closed (f.app t)

theorem adjoint (g : Cocycle Y) (f : Map X Y) (u : H₁ X) :
    (g.pull f).pair u = g.pair (push f u) := by
  refine Quotient.inductionOn u ?_
  intro a
  exact (mapped f.app g.value a.chain).symm

end WeakUnits.Pasting.Integral
