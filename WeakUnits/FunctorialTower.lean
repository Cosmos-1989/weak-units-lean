module
public import WeakUnits.FunctorialWeakUnit

@[expose] public section

/-! # Recursive admissibility through strict composition functors in every finite dimension -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Realization (send Pointwise)
open Labels.Arrays (Closed table strict_value)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w}

open Pasting.Translation (Test)
open Labels.Arrays (WeakAt)
variable {x : A.X a} {p : U.layer.X (bd x x)}

open Pasting (HEquiv)
open Pasting.Translation (evaluate test_iff flip)
open Pasting.Coordinates (joint)

/-- No selected unit or selector is part of the data. -/
def Functorial : {B : Type} → {d n : Nat} → {S : Signature B d w} → Tower w S n → Prop
  | _,_,_,_,.last _ => True
  | _,_,_,_,.step h A U =>
      Functorial U ∧ ∀ a, ∃ D : Binary h U a, ∀ x : A.X a, ∃ p : Cells.Hom U.layer x x, WeakUnit D p

theorem layer_iff (r : U.Recursive) :
    Labels.Arrays.Admits (N := U.system) (h := h) (step h A U).marks ↔
    ∀ a, ∃ D : Binary h U a, ∀ x : A.X a, ∃ p : Cells.Hom U.layer x x, WeakUnit D p := by
  constructor
  · intro l a
    refine ⟨realized r (l.closed a),?_⟩
    intro x
    obtain ⟨v,k⟩ := l.units a x
    refine ⟨read U v,(unit_test r (l.closed a) _ _).mpr ?_⟩
    rw [name_read]
    exact k
  intro g
  have c : ∀ a, Closed h U.marks a :=
    fun a => (diagram_iff r).mp (g a).choose.toDiagram
  refine ⟨c,?_⟩
  intro a x
  obtain ⟨D,k⟩ := g a
  obtain ⟨q,b⟩ := k x
  exact ⟨name U q,(unit_test r (c a) D q).mp b⟩

theorem functorial_iff (R : Tower w S n) : Functorial R ↔ R.Recursive := by
  induction R with
  | last => exact Iff.rfl
  | step h A U ih =>
    rw [Functorial,Recursive,ih]
    exact and_congr_right fun r => (layer_iff r).symm

theorem weak_iff (r : (step h A U).Recursive) (D : Binary h U a) (p : U.layer.X (bd x x)) :
    WeakUnit D p ↔ UnitCell h U p :=
  (unit_test r.tail (r.admits.closed a) D p).trans (unit_iff r p)

theorem compare_units (r : U.Recursive) (D D' : Binary h U a) (p : U.layer.X (bd x x)) :
    WeakUnit D p ↔ WeakUnit D' p :=
  let c := (diagram_iff r).mp D.toDiagram
  (unit_test r c D p).trans (unit_test r c D' p).symm

end
end WeakUnits.Cells.Native.Tower.Tensor
