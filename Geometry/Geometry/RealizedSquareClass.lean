module
public import Geometry.SingularClass

@[expose] public section

/-! # The period-one class in singular homology of the realized proper presentation nerve -/

namespace WeakUnits.Geometry.IntegralPath
open CategoryTheory Opposite Limits
open SSet Convexity
open scoped Simplicial BigOperators
open Pasting Pasting.Integral
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
    {X Y : Pasting.Simp} {m n : ℕ} (R : C)

namespace Period
variable [CategoryWithHomology C]
open IntegralChains (hom ofClass)

namespace Square
open Cells.Plane Cells.Plane.SquareExample
open IntegralChains.Example (integers included labelled)

abbrev original : Retract R (H R (space actual)) := realized R detected
abbrev afterNaming : Retract R (H R (space labelled)) := realized R named

theorem transported : (original R).i ≫
    (IntegralChains.singular R 1).map (realize splitting.to) = (afterNaming R).i := by
  change ((IntegralChains.Example.original R).i ≫ toSingular R actual) ≫ _ =
    (IntegralChains.Example.namedCopy R).i ≫ toSingular R labelled
  rw [Category.assoc,← natural_map,← Category.assoc,IntegralChains.Example.agrees]

abbrev abelian (X : Pasting.Simp) :=
  H (C := AddCommGrpCat.{0}) integers (space X)

abbrev cycle : ℤ →+ ↥(abelian actual) := (original integers).i.hom
abbrev degree : ↥(abelian actual) →+ ℤ := (original integers).r.hom

theorem integral (i : ℤ) : degree (cycle i) = i :=
  ConcreteCategory.congr_hom (original integers).retract i

theorem preserves (i : ℤ) :
    (toSingular integers actual).hom (included i) = cycle i := rfl

theorem nonzero : cycle 1 ≠ 0 := by
  intro e
  have h := integral 1
  rw [e,map_zero] at h
  exact zero_ne_one h

theorem example_10_2 :
    Function.Injective cycle ∧ (∀ i, degree (cycle i) = i) ∧ cycle 1 ≠ 0 ∧
    (∀ i, (toSingular integers actual).hom (included i) = cycle i) ∧
    ∃ s : endsOf,
      (IntegralChains.singular integers 1).map (realize (splitting.to.thenMap (enlarge s))) = 0 := by
  obtain ⟨s⟩ := Ribbon.Construction.choose p seamless (Nat.le_of_eq two_branches.symm)
  exact ⟨Function.LeftInverse.injective integral,integral,nonzero,preserves,s,
    IntegralChains.Example.padded_singular _ s 1 (by decide)⟩

end Square

end Period

end
end WeakUnits.Geometry.IntegralPath
