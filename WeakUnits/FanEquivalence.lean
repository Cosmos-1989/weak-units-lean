module
public import WeakUnits.ShearCoordinates

@[expose] public section

/-! # An induction from the two triangle comparisons to every fan -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

namespace Shear
open Pasting.Coordinates (Gives joint)
open Pasting.Arc (fibre)
variable (E : Diagram ord)

abbrev list (K : Simp) (n : Nat) := Pasting.Families.pi (fun _ : Vtx n => K)

def push {M : Type} (u : Vtx n → M) (v : M) (i : Vtx (n+1)) : M :=
  Fin.lastCases (motive := fun _ => M) v u i

theorem push_last {M : Type} (u : Vtx n → M) (v : M) : push u v (Fin.last _) = v :=
  Fin.lastCases_last (motive := fun _ => M)

theorem push_cast {M : Type} (u : Vtx n → M) (v : M) (i : Vtx n) : push u v i.castSucc = u i :=
  Fin.lastCases_castSucc (motive := fun _ => M) _

def split (K : Simp) (n : Nat) : SimpIso (list K (n+1)) (times (list K n) K) where
  to := ⟨fun t => (fun i => t i.castSucc,t (Fin.last _)),fun _ _ => rfl⟩
  inv :=
    { app := fun t => push t.1 t.2
      natural := fun u t => funext fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact (push_last _ _).trans (congrArg (K.act u) (push_last t.1 t.2).symm)
        exact (push_cast _ _ j).trans (congrArg (K.act u) (push_cast t.1 t.2 j).symm) }
  left t := funext fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact push_last _ _
    exact push_cast _ _ _
  right t := Prod.ext (funext fun j => push_cast t.1 t.2 j) (push_last t.1 t.2)

def lone (K : Simp) : SimpIso (list K 0) K where
  to := Pasting.Families.atCoord _ (0 : Vtx 0)
  inv := ⟨fun t _ => t,fun _ _ => rfl⟩
  left t := funext fun v => congrArg t (Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v.isLt)).symm)
  right _ := rfl

theorem fan_zero : HEquiv (allRays E 0) := by
  apply HEquiv.cancel_right (HEquiv.of_iso (lone _))
  have e : (allRays E 0).thenMap (lone _).to = Pasting.identity _ :=
    Pasting.Map.ext fun t => (congrArg (fun u => (E.res u).app t) zero).trans (E.unit _)
  rw [e]
  exact Pasting.Coordinates.identity _

theorem fan_succ (n : Nat) : (allRays E (n+1)).thenMap (split _ n).to =
    joint ((E.res (initial (n+1))).thenMap (allRays E n)) (E.res (long (n+1))) :=
  Pasting.Map.ext fun t => Prod.ext (funext fun i =>
    (congrArg (fun g => Map.app g t) (trace E (initial_ray i))).symm) rfl

theorem fan {E : Diagram ord} (h : Pairwise E) (k : ∀ n, KanObject (E.obj n))
    (l : ∀ n, KanFibration (E.res (initial (n+1)))) (n : Nat) : HEquiv (allRays E n) := by
  induction n with
  | zero => exact fan_zero _
  | succ n ih =>
    apply HEquiv.cancel_right (HEquiv.of_iso (split _ n))
    rw [fan_succ]
    exact Pasting.Coordinates.combine (l n) (k _) (k _) (extend_last h n) ih
      (Pasting.Families.kan fun _ => k _)

end Shear
end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
