module
public import WeakUnits.SubstitutionLaws

@[expose] public section

/-! # Canonical retyping of a lower shape over a fixed one-dimensional layer -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel
variable {G K L : U.Ends → Type}
namespace Subst

variable {X Y : (siteCat 2).Obj}

def lower (K : U.Ends → Type) {X} (s : (pureNerve (two G)).obj X) (h : PureSite.low 2 X) :
    (pureNerve (two K)).obj X := by
  cases X with
  | none => cases s
  | some X =>
    exact ⟨s.node,fun i => ⟨(s.cell i).node,fun j => False.elim (h i j)⟩⟩

theorem lower_eq (f : Subst G K) (s : (pureNerve (two G)).obj X) (h : PureSite.low 2 X) :
    lower K s h = f.nerve.app s := by
  cases X with
  | none => cases s
  | some X =>
    refine Native.String.ext (fun _ _ => rfl) ?_
    intro i
    apply heq_of_eq
    exact Native.String.ext (fun _ _ => rfl) (fun j => False.elim (h i j))

theorem lower_twice (K L : U.Ends → Type) (s : (pureNerve (two G)).obj X) (h : PureSite.low 2 X) :
    lower L (lower K s h) h = lower L s h := by
  cases X with
  | none => cases s
  | some X => rfl

theorem lower_back (f : Subst G K) (s : (pureNerve (two K)).obj X) (h : PureSite.low 2 X) :
    f.nerve.app (lower G s h) = s := by
  rw [← lower_eq f _ h,lower_twice,lower_eq (unchanged K),nerve_unchanged]

theorem back_lower (f : Subst G K) (s : (pureNerve (two G)).obj X) (h : PureSite.low 2 X) :
    lower G (f.nerve.app s) h = s := by
  rw [← lower_eq f _ h,lower_twice,lower_eq (unchanged G),nerve_unchanged]

theorem lower_inj (f : Subst G K) (h : PureSite.low 2 X) :
    Function.Injective (f.nerve.app (x := X)) :=
  fun a b e => (back_lower f a h).symm.trans ((congrArg (fun s => lower G s h) e).trans
    (back_lower f b h))

theorem lower_pull (f : Subst G K) (u : (siteCat 2).hom X Y)
    (s : (pureNerve (two K)).obj Y) (h : PureSite.low 2 Y) (k : PureSite.low 2 X) :
    lower G ((pureNerve (two K)).res u s) k =
      (pureNerve (two G)).res u (lower G s h) := by
  apply lower_inj f k
  rw [lower_back,f.nerve.natural,lower_back]

end Subst

end
end WeakUnits.Cells.Plane
