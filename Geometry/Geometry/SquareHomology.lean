module
public import Geometry.CocyclePairing
public import Geometry.SquarePadding

@[expose] public section

/-! # Coefficients as a retract of first homology of the actual square example -/

namespace WeakUnits.Geometry.IntegralChains
open CategoryTheory Limits
open scoped Simplicial
open Pasting Pasting.Integral
noncomputable section
universe u v
variable {A B : Type} {M : Type*} [AddCommGroup M]
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
    {X Y : Pasting.Simp} {m n : ℕ} (R : C)

variable [CategoryWithHomology C]
open HomologicalComplex

namespace Example
open Cells.Plane.SquareExample
open Theta.Positive.PureSite.Term (presentations)

abbrev labelled := Bar.nerve (presentations tagged)
abbrev original : Retract R (hom R actual) := summand R detected
abbrev namedCopy : Retract R (hom R labelled) := summand R named

theorem agrees :
    (original R).i ≫ SSet.homologyMap (arrow splitting.to) R 1 = (namedCopy R).i :=
  (natural R (cls detected.cycle) splitting.to).symm

theorem kills_summand (s : endsOf) :
    (namedCopy R).i ≫ SSet.homologyMap (arrow (enlarge s)) R 1 = 0 :=
  (natural R (cls named.cycle) (enlarge s)).symm.trans
    ((congrArg (ofClass R) (killed s (cls named.cycle))).trans (ofClass_zero R))

theorem kernel (s : endsOf) :
    (original R).i ≫ SSet.homologyMap (arrow splitting.to) R 1 ≫
      SSet.homologyMap (arrow (enlarge s)) R 1 = 0 := by
  rw [← Category.assoc,agrees,kills_summand]

theorem nonzero (h : ¬ IsZero R) : (original R).i ≠ 0 := by
  intro he
  apply h
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← (original R).retract, he, zero_comp]

end Example

end
end WeakUnits.Geometry.IntegralChains
