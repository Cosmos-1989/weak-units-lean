module
public import WeakUnits.SubsiteExtensionFibrant
public import WeakUnits.DerivedRightUnit

@[expose] public section

/-! # Computing the coherent limit of a fibrant diagram on a full subsite -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Subsite
variable {C : Cat} {W : Wide C} {P : Space W}
variable {S : Subsite W} {Y : Space S.arrows}

open Ran.Strict (obj counit)

def strict (S : Subsite W) (P : Space W) : Mor P (extend (P.pull S.root)) :=
  induce (P.pull S.root).id

def compare (S : Subsite W) (Y : Space S.arrows) :
    Mor (extend Y) (obj S.root Y) :=
  Ran.Strict.lift (evaluate Y)

def inverse (S : Subsite W) (Y : Space S.arrows) :
    Mor (obj S.root Y) (extend Y) :=
  induce (counit S.root Y)

theorem comparison (S : Subsite W) (Y : Space S.arrows) : (compare S Y).Weak := by
  apply Mor.weak_of_inverse (b := inverse S Y)
  · apply extract_injective
    change ((compare S Y).pull S.root).seq (extract (induce (counit S.root Y))) = evaluate Y
    rw [extract_induce]
    exact Ran.Strict.right _
  apply Ran.Strict.one
  change ((inverse S Y).pull S.root).seq
    (Ran.Strict.restrictTo (Ran.Strict.lift (evaluate Y))) = counit S.root Y
  rw [Ran.Strict.right]
  exact extract_induce _

def coherent (S : Subsite W) (Y : Space S.arrows) :
    Mor (extend Y) (Ran.extend S.root Y) :=
  (compare S Y).seq (Ran.Strict.compare S.root Y)

theorem coherent_weak (k : Fibrant Y) : (coherent S Y).Weak :=
  fun x => (comparison S Y x).comp (Ran.Strict.weak k x)

theorem factors (S : Subsite W) (P : Space W) :
    (strict S P).seq (coherent S (P.pull S.root)) = Ran.unit S.root P := by
  have a : (strict S P).seq (compare S (P.pull S.root)) =
      Ran.Strict.lift (P.pull S.root).id := by
    apply Ran.Strict.one
    change ((strict S P).pull S.root).seq (Ran.Strict.restrictTo
      (Ran.Strict.lift (evaluate _))) = Ran.Strict.restrictTo (Ran.Strict.lift _)
    rw [Ran.Strict.right,Ran.Strict.right]
    exact extract_induce _
  change ((strict S P).seq (compare S _)).seq (Ran.Strict.compare S.root _) = _
  rw [a,Ran.compare_lift]
  exact Mor.ext fun _ _ _ => Bar.Cone.ext fun _ _ => rfl

theorem strict_iff (k : Fibrant (P.pull S.root)) (x : C.Obj) :
    HEquiv ((strict S P).val x) ↔ HEquiv ((Ran.unit S.root P).val x) := by
  rw [← factors]
  exact ⟨fun h => h.comp (coherent_weak k x),HEquiv.cancel_right (coherent_weak k x)⟩

end Subsite
end
end WeakUnits.Theta.Positive
