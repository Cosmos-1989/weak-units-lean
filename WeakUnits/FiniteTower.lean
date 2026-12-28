module
public import WeakUnits.NativeMorphism

@[expose] public section

/-! # Nonunital globular categories in arbitrary finite dimension

A tower above a boundary signature starts at dimension d and has n
remaining directions. Each successor adds the actual pairs of parallel
cells as boundaries and retains all lower products. The root has d = 0
and precisely n directions available. No unit is chosen.
-/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section

namespace Native
variable {B C D : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {A : Layer S} {A' : Layer T} {h : d < w} {f : FaceMap S T}

inductive Tower (w : Nat) : {B : Type} → {d : Nat} → Signature B d w → Nat → Type 1 where
  | last {B : Type} {d : Nat} {S : Signature B d w} (A : Layer S) : Tower w S 0
  | step {B : Type} {d n : Nat} {S : Signature B d w} (h : d < w) (A : Layer S)
      (U : Tower w A.next n) : Tower w S (n+1)

abbrev Globular (n : Nat) := Tower n (initial n) n

namespace Tower

def system : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    Tower w S n → System S (site n)
  | _,_,_,_,.last A => constant A (site 0)
  | _,_,_,_,.step h _ U => extend h (system U)

def nerve (U : Tower w S n) (a : B) := U.system.space a

def layer {B : Type} {d n : Nat} {S : Signature B d w} (X : Tower w S n) : Layer S :=
  Tower.casesOn (motive := fun {_ _} S _ _ => Layer S) X (fun A => A) (fun _ A _ => A)

def tail (U : Tower w S (n+1)) : Tower w U.layer.next n :=
  match U with
  | .step _ _ V => V

theorem bound (U : Tower w S (n+1)) : d < w := by
  cases U with
  | step h _ _ => exact h

theorem rebuild (U : Tower w S (n+1)) : step U.bound U.layer U.tail = U := by
  cases U
  rfl

theorem at_zero (U : Tower w S 0) : last U.layer = U := by cases U; rfl

end Tower

end Native
end
end WeakUnits.Cells
