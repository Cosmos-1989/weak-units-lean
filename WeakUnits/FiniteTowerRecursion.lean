module
public import WeakUnits.FiniteTowerFunctor
public import WeakUnits.TranslationTest

@[expose] public section

/-! # Recursive admissibility and realization in every finite dimension

Only the inner tests, closure of the inner markings under composition,
and weak units for the two translations are inputs. Product and hom
comparisons are consequences at each step.
-/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section

namespace Native
variable {B C D : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {A : Layer S} {A' : Layer T} {h : d < w} {f : FaceMap S T}
open Labels (FamilyOf ClassOf atoms down Correct)
open Disks (globes)
namespace Tower
open Labels.Arrays (UnitMarking Admits WeakAt LayerTest IsIdentity)
open Rect.Prolong.Tables (ProductCompatible)

def Recursive : {B : Type} → {d n : Nat} → {S : Signature B d w} → Tower w S n → Prop
  | _,_,_,_,.last _ => True
  | _,_,_,_,.step h A U => Recursive U ∧
      Admits (n := _) (N := U.system) (h := h) (step h A U).marks

variable {U : Tower w A.next n}

theorem unit_marks (h : d < w) (U : Tower w A.next n) :
    UnitMarking (N := U.system) (h := h) (step h A U).marks := fun _ _ => Iff.rfl

namespace Recursive

theorem tail (r : Recursive (step h A U)) : Recursive U := r.1

theorem admits (r : Recursive (step h A U)) :
    Admits (N := U.system) (h := h) (step h A U).marks := r.2

theorem products {Q : Tower w S n} (r : Recursive Q) : ProductCompatible Q.marks := by
  induction Q with
  | last => exact FourNerve.basis _
  | step h A U ih =>
    exact (r.admits.layer (ih r.tail) (unit_marks h U)).products

theorem test (r : Recursive (step h A U)) :
    LayerTest (N := U.system) (h := h) (step h A U).marks r.tail.products :=
  r.admits.layer r.tail.products (unit_marks h U)

theorem correct (r : Recursive (step h A U)) :
    Correct (N := U.system) (h := h) (step h A U).marks := r.test.correct

theorem weak (r : Recursive (step h A U)) {a : B} {x : A.X a}
    (v : Cells.Hom (atoms U.system) x x) :
    WeakAt (U := (step h A U).marks) (h := h) (N := U.system)
      (r.admits.closed a) v ↔ Acts (atoms U.system) ⟨d,h⟩ rfl (ClassOf U.marks) v :=
  r.test.weak_at v

theorem truncated {Q : Tower w S (n+1)} (r : Recursive Q) (a : B) :
    (topRim n).ZeroFibres (Q.real a) := by
  induction n generalizing B d with
  | zero =>
    cases Q with
    | step h A U =>
      exact Labels.first_truncated (D := (step h A U).marks) (N := U.system) (h := h) r.correct a
  | succ n ih =>
    cases Q with
    | step h A U =>
      exact Labels.upper_truncated (D := (step h A U).marks) (N := U.system) (h := h)
        r.correct (fun b => ih r.tail b) a

end Recursive
end Tower
end Native
end
end WeakUnits.Cells
