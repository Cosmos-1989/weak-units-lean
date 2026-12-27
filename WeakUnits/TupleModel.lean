module
public import WeakUnits.TamRecComparison

@[expose] public section

/-! # Tamsamani objects tested only on the Segal map at each tuple -/

namespace WeakUnits.Tamsamani.Recursive.Essential
open Transfer
universe u

/-- The tuple version avoids any choice of inverses to the Segal maps. -/
def Tuples {n : Nat} : Space.{u} n → Prop :=
  Nat.rec (motive := fun k => Space.{u} k → Prop) IsSet
    (fun _ P X => Globular X ∧ (∀ m, P (layer X m)) ∧
      ∀ m (a : Tuple X m), DK (segalMap a)) n

def tupleSets (n : Nat) : Ordinary.Relative.{u+1,u} where
  Obj := {X : Space.{u} n // Tuples X}
  Hom X Y := Hom X.val Y.val
  one X := Hom.id X.val
  mul f g := f.comp g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := DK f

theorem tuples_iff {n : Nat} (X : Space.{u} n) : Tuples X ↔ T X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [criterion X]
    exact and_congr Iff.rfl (and_congr (forall_congr' (fun m => ih (layer X m))) Iff.rfl)

theorem tupleSets_eq (n : Nat) : tupleSets.{u} n = sets n := by
  have e : @Tuples.{u} n = @T.{u} n := funext fun X => propext (tuples_iff X)
  let full (P : Space.{u} n → Prop) : Ordinary.Relative.{u+1,u} :=
    { Obj := {X : Space.{u} n // P X}
      Hom X Y := Hom X.val Y.val
      one X := Hom.id X.val
      mul f g := f.comp g
      left _ := rfl
      right _ := rfl
      assoc _ _ _ := rfl
      weak f := DK f }
  exact congrArg full e

end WeakUnits.Tamsamani.Recursive.Essential
