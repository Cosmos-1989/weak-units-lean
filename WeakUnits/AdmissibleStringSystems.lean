module
public import WeakUnits.HomValueCondition
public import WeakUnits.HomotopyClasses

@[expose] public section

/-! # Descent of the Segal and hom conditions across a weak equivalence of object spaces -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}

namespace Diagram
variable (P : Inner C)

theorem test_along (A : Diagram C) (z : Points (objects A) n k) (u : Arrow l k) :
    (rows A k).Test P z ↔ (rows A l).Test P ((objects A).act u ∘ z) :=
  Rows.Mor.Weak.test (f := restrict A u) (restrict_weak A u) P z

theorem test_component (A : Diagram C) {z w : Points (objects A) n 0}
    (h : (Power (objects A) n).cls z = (Power (objects A) n).cls w) :
    (rows A 0).Test P z ↔ (rows A 0).Test P w := by
  have d : Components.Path (Power (objects A) n).edges z w := Quotient.exact h
  clear h
  induction d with
  | step e =>
    obtain ⟨t,rfl,rfl⟩ := e
    exact (test_along P A t (Pasting.Cylinder.const 0 0)).symm.trans
      (test_along P A t (Pasting.Cylinder.const 1 0))
  | rev _ e => exact e.symm
  | concat _ _ e f => exact e.trans f

theorem transport {f : A.Hom B} (h : Labels.System.Weak f) :
    IsAlgebra P A ↔ IsAlgebra P B := by
  rw [check_vertices,check_vertices]
  have w := (vertex_test f).mp h
  constructor
  · intro b n z
    obtain ⟨t,e⟩ := (power_equiv (S := A.parameter) (T := B.parameter) w.1 n).onto z
    apply (test_component P B e).mp
    exact (Rows.Mor.Weak.test (f := induced f 0) w.2 P t).mp (b t)
  · intro b n z
    exact (Rows.Mor.Weak.test (f := induced f 0) w.2 P z).mpr (b _)

end Diagram

theorem transport_bundle (P : Inner C) {f : M.Hom N} (h : Family.Weak f) :
    IsBundle P M ↔ IsBundle P N :=
  (check_fibres P M).symm.trans
    ((Diagram.transport P (f := (sections C).map f) ((sections C).weak f h)).trans
      (check_fibres P N))

end
end WeakUnits.Theta.Positive.Rect.Algebra
