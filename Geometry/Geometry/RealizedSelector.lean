module
public import Geometry.GeometricTranslations
public import Geometry.ConstantNerves
public import WeakUnits.EndomorphismCriterion

@[expose] public section

variable {width : Nat}

/-! # Homotopies between the continuous maps and comparison with the intrinsic test -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Units
open Cells Cells.Native Cells.Native.Tower Cells.Native.Tower.Coord
open Cells.Native.Tower.Tensor
open ComponentsOfSpace (induced one_iff joined_iff)
open Theta Theta.Site

open Cells.Native.J
open Cells.Native.Labels.Arrays (Closed)
variable {B : Type} {d n : ℕ} {S : Signature B d width} {A : Layer S} {a : B}
  {U : Tower width A.next n} {h : d < width} {x : A.X a} {e : d+1+n ≤ width}
  {q : U.layer.X (bd x x)} (r : U.Recursive) (D : Binary h U a)
  (t : Choice e U q) (y : A.X a) (z : (theta n).Obj)

theorem along {X Y Z : Pasting.Simp} {f : Pasting.Map X Y} {g : Pasting.Map Y Z}
    {l : Pasting.Map X Z} (m : Pasting.Homotopic l (f.thenMap g)) :
    ContinuousMap.Homotopic (realize l).hom ((realize g).hom.comp (realize f).hom) := by
  have k := realize_homotopic m
  rw [realize_comp] at k
  exact k

theorem left_triangle [UpToFour width] :
    ContinuousMap.Homotopic
      (realize (((left_marked r ((diagram_iff r).mp D.toDiagram) t y).action ()).val z)).hom
      ((realize (lambda D q y z)).hom.comp
        (realize (((left_proj_marked (h := h) r t y).action ()).val z)).hom) :=
  along (lambda_span r D t y z)

theorem right_triangle [UpToFour width] :
    ContinuousMap.Homotopic
      (realize (((right_marked r ((diagram_iff r).mp D.toDiagram) t y).action ()).val z)).hom
      ((realize (rho D q y z)).hom.comp
        (realize (((right_proj_marked (h := h) r t y).action ()).val z)).hom) :=
  along (rho_span r D t y z)

include r in
theorem selector_iff [UpToFour width] {p : U.layer.X (bd x x)} (u : WeakUnit D p) :
    Test D q ↔ strictTranslations h t :=
  (test_iff r u q).trans (strict_test ((functorial_iff _).mpr r) D t)

/-- In a recursive tower the geometric test is exactly the criterion on
raw cells. The proof supplies the reference unit at the given object. -/
theorem intrinsic_iff [UpToFour width] (g : (Tower.step h A U).Recursive) :
    Test D q ↔ passes h t := by
  obtain ⟨p,u⟩ := all_weak g D x
  have c := (diagram_iff g.tail).mp D.toDiagram
  exact (test_iff g.tail u q).trans ((unit_test g.tail c D q).trans (test_choice c g.tail t))

end Units
end
end WeakUnits.Geometry
