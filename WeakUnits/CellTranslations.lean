module
public import WeakUnits.CellMorphisms
public import WeakUnits.BinaryActions

@[expose] public section

/-! # Dwyer–Kan conditions for both products with a strict map -/

namespace WeakUnits.Cells.Native.Tower.Coord
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf ClassOf Related atoms down)
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {a : B}

open Labels.Binary
variable {V : Tower w T n} {U : Tower w S n} {f : FaceMap T S} {i : Fin w} {b : C} {z : B}

def leftDK : {B C : Type} → {d n : Nat} → {S : Signature B d w} → {T : Signature C d w} →
    {f : FaceMap T S} → {V : Tower w T n} → {U : Tower w S n} → Strict f V U →
    {a z : B} → {b : C} → {i : Fin w} → S.P i (f.map b) a z → Prop
  | _,_,_,_,_,_,_,_,_,@Strict.last _ _ _ _ _ _ _ A' A p,a,_,b,_,j =>
    let op := fun v : A'.X b × A.X a => A.op j (p.val b v.1) v.2
    Function.Injective op ∧ Function.Surjective op
  | _,_,_,_,_,_,_,_,_,@Strict.step _ _ _ _ _ _ _ _ h _ A _ U p q,_,z,b,_,j =>
    (∀ t, ∃ y x, equivalent (step h A U) z (A.op j (p.val b y) x) t) ∧
      ∀ y y' x x', leftDK q (b := bd y y') (low j (p.val b y) (p.val b y') x x')


def rightDK : {B C : Type} → {d n : Nat} → {S : Signature B d w} → {T : Signature C d w} →
    {f : FaceMap T S} → {V : Tower w T n} → {U : Tower w S n} → Strict f V U →
    {a z : B} → {b : C} → {i : Fin w} → S.P i a (f.map b) z → Prop
  | _,_,_,_,_,_,_,_,_,@Strict.last _ _ _ _ _ _ _ A' A p,a,_,b,_,j =>
    let op := fun v : A.X a × A'.X b => A.op j v.1 (p.val b v.2)
    Function.Injective op ∧ Function.Surjective op
  | _,_,_,_,_,_,_,_,_,@Strict.step _ _ _ _ _ _ _ _ h _ A _ U p q,_,z,b,_,j =>
    (∀ t, ∃ x y, equivalent (step h A U) z (A.op j x (p.val b y)) t) ∧
      ∀ x x' y y', rightDK q (b := bd y y') (low j x x' (p.val b y) (p.val b y'))

end
end WeakUnits.Cells.Native.Tower.Coord
