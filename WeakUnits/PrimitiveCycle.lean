module
public import WeakUnits.NerveHomology

@[expose] public section

/-! # Transport of a cycle admitting an integral cocycle of period one -/

namespace WeakUnits.Pasting.Integral
open Theta.Strings (endpoints triangle arrow_ext)
open Cylinder (const)
variable {X Y Z : Simp} {A B : Type}

open Ordinary Bar

def isoOfInverse {J K : Category.{0,0}} (f : Fun J K) (g : Fun K J)
    (l : Bar.seq f g = Bar.ident J) (r : Bar.seq g f = Bar.ident K) :
    SimpIso (nerve J) (nerve K) where
  to := induced f
  inv := induced g
  left x := congrArg (fun t => Bar.String.post x t) l
  right x := congrArg (fun t => Bar.String.post x t) r

theorem return_iso (i : SimpIso X Y) (u : H₁ X) : push i.inv (push i.to u) = u := by
  rw [← push_seq,show i.to.thenMap i.inv = identity X from Map.ext i.left,push_id]

structure Primitive (X : Simp) where
  cycle : Cycle X
  cocycle : Cocycle X
  period : cocycle.pair (cls cycle) = 1

namespace Primitive
variable (t : Primitive X)

def carry (i : SimpIso X Y) : Primitive Y where
  cycle := t.cycle.image i.to
  cocycle := t.cocycle.pull i.inv
  period := by rw [adjoint,← push_class,return_iso,t.period]

theorem nonzero : cls t.cycle ≠ 0 :=
  t.cocycle.detects (by rw [t.period]; decide)

theorem nonexact (g : X.obj 0 → Int) : t.cocycle.value ≠ d₀ X g := by
  intro e
  exact (by decide : (1 : Int) ≠ 0) (t.period.symm.trans (t.cocycle.exact_zero g e _))

theorem not_contractible {J : Category.{0,0}} (a : Primitive (nerve J)) :
    ¬ Nonempty (Contracts J) := fun ⟨k⟩ => a.nonzero (vanishes k _)

end Primitive

end WeakUnits.Pasting.Integral
