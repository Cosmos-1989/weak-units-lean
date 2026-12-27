module
public import WeakUnits.FiniteUnitMaps

@[expose] public section

/-! # The Dwyer–Kan test for the functorial realization in all dimensions -/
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
variable {U : Tower w A.next n} {V : Tower w A'.next n}
    {p : Step f A A'} {q : Strict p.next U V}

namespace Strict
open Realization (Pointwise)
open Labels (Related EquivAll)

theorem inner {p : Step f A A'} {q : Strict p.next U V}
    (e : Marked (Strict.step (h := h) p q)) : Marked q :=
  Labels.next (n := n) (m := q.onNerve) (h := h)
    (D := (Tower.step h A U).marks) (D' := (Tower.step h A' V).marks) e

theorem dk_step (r : Recursive (Tower.step h A U)) (s : Recursive (Tower.step h A' V))
    (e : Marked (Strict.step (h := h) p q)) (a : B) :
    Pointwise (Marked.action e a) ↔
      (∀ y, ∃ x, Related (N := V.system) (h := h)
        (Tower.step h A' V).marks (f.map a) (p.val a x) y) ∧
        ∀ x y : A.X a, Pointwise (Marked.action (inner e) (bd x y)) :=
  Labels.step_criterion (m := q.onNerve) (h := h) (D := (Tower.step h A U).marks)
    (D' := (Tower.step h A' V).marks) e r.correct s.correct a

/-- On the last layer use bijections. Each earlier layer tests essential
surjectivity at every boundary already in the source. -/
def DK : {B C : Type} → {d n : Nat} → {S : Signature B d w} → {T : Signature C d w} →
    {f : FaceMap S T} → {U : Tower w S n} → {V : Tower w T n} → Strict f U V → Prop
  | _,_,_,_,_,_,_,_,_,.last p => ∀ a, Function.Injective (p.val a) ∧ Function.Surjective (p.val a)
  | _,_,_,_,_,_,_,_,_,@Strict.step _ _ _ _ _ _ _ _ h _ A' _ V p q =>
    p.OntoMod (Related (N := V.system) (h := h) (Tower.step h A' V).marks) ∧ DK q

theorem criterion {X : Tower w S n} {Y : Tower w T n} {u : Strict f X Y}
    (r : Recursive X) (s : Recursive Y) (e : Marked u) :
    (∀ a, Pointwise (Marked.action e a)) ↔ DK u := by
  induction u with
  | last p => exact Labels.last_layer e
  | @step B C d n S T f h A A' U V p q ih =>
    exact (Labels.layer_criterion (m := q.onNerve) (h := h)
      (D := (Tower.step h A U).marks) (D' := (Tower.step h A' V).marks)
      e r.correct s.correct).trans (and_congr_right fun _ => ih r.tail s.tail (inner e))

end Strict
end Tower
end Native
end
end WeakUnits.Cells
