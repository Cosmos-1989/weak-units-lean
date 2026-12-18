module
public import WeakUnits.DiscreteCompleteness
public import WeakUnits.SumDiagrams

@[expose] public section

/-! # Embedding a disjoint union into a product without choosing points of empty summands -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Assembly
noncomputable section
open Pasting (SimpIso)
open Pasting.Families (pi)
variable {I : Type} {E F : I → Space W} {Y : I → Pre C}
    {B : Collapses C}

open Outer (CompleteSegal Total)
open Realization
namespace Sums

def casesMap (f : ∀ i, Transform (Y i) T) : Transform (fullSum Y) T where
  val x := ⟨fun t => ((f t.1).val x).app t.2,fun u t => ((f t.1).val x).natural u t.2⟩
  natural u t := (f t.1).natural u t.2

def constantAt (X : Pre C) {T : Pre C} (v : (T.obj C.pt).obj 0) : Transform X T where
  val x :=
    { app := fun {_} _ => (T.act (C.last x)).app ((T.obj _).constant v _)
      natural := fun u _ => (congrArg (T.act (C.last x)).app ((T.obj _).constant_natural v u).symm).trans
        ((T.act _).natural u _) }
  natural := by
    intro x y m f t
    exact ((T.comp f (C.last y) _).trans (congrArg
      (fun g => (T.act g).app ((T.obj _).constant v m)) (C.unique _))).symm

abbrev Used (Y : I → Pre C) := {i // Nonempty ((Y i).obj C.pt |>.obj 0)}

variable (Y : I → Pre C)

def factor : Option (Used Y) → Pre C
  | none => disc C (Used Y)
  | some j => Y j.val

def put (j : Used Y) (i : I) : Transform (Y i) (Y j.val) := by
  classical
  exact if h : i = j.val then h ▸ (show Transform (Y i) (Y i) from
    ⟨fun _ => Pasting.identity _,fun _ _ => rfl⟩)
    else constantAt _ (T := Y j.val) (Classical.choice j.property)

theorem put_same (j : Used Y) (z : ((Y j.val).obj x).obj m) :
    ((put Y j j.val).val x).app z = z := by
  unfold put
  rw [dite_eq_left rfl]
  rfl

variable (v : ∀ x, C.hom C.pt x)

def tag : Transform (fullSum Y) (disc C (Used Y)) where
  val x :=
    { app := fun t => ⟨t.1,⟨((Y t.1).obj C.pt).act (Arrow.pick 0) (((Y t.1).act (v x)).app t.2)⟩⟩
      natural := fun _ _ => Subtype.ext rfl }
  natural _ _ := Subtype.ext rfl

def putAll : Transform (fullSum Y) (fullProd (factor Y)) :=
  gather (Y := factor Y) fun
    | none => tag Y v
    | some j => casesMap (put Y j)

def select : Transform (fullProd (factor Y)) (fullSum Y) where
  val _ := ⟨fun t => ⟨(t none).val,t (some (t none))⟩,fun _ _ => rfl⟩
  natural _ _ := rfl

theorem select_put (x : C.Obj) (m : Nat) (t : ((fullSum Y).obj x).obj m) :
    ((select Y).val x).app (((putAll Y v).val x).app t) = t :=
  congrArg (Sigma.mk t.1) (put_same Y (((tag Y v).val x).app t) t.2)

def initialPoint : ∀ (n : Nat) (x : (theta n).Obj), (theta n).hom (theta n).pt x
  | 0, _ => ()
  | _+1, x => vertex x 0 (Nat.zero_le _)

theorem complete_sum {Y : I → Pre (theta n)} (h : ∀ i, CompleteSegal (Y i)) :
    CompleteSegal (fullSum Y) := by
  apply retract (putAll Y (initialPoint n)) (select Y) (select_put Y (initialPoint n))
  exact Assembly.complete (Y := factor Y) (fun
    | none => discrete_complete n (Used Y)
    | some j => h j.val)

end Sums
end
end Assembly

end Positive
end WeakUnits.Theta
