module
public import Geometry.SquareLoop
public import Geometry.ConstantNerves
public import Geometry.Subdivisions

@[expose] public section

/-! # Example 10.2 on geometric realizations and the kernel of labelled padding -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace SquareLoop

open IntegralPath Cells.Plane.SquareExample


open Cells.Plane

abbrev atPresentation := (homeo coordinates.symm) baseVertex

def original : FundamentalGroup (space actual) atPresentation :=
  FundamentalGroup.map (realize coordinates.inv).hom baseVertex generator

theorem original_powers : Function.Injective (fun n : ℤ => original ^ n) :=
  Loops.powers (homeo coordinates.symm).toHomotopyEquiv _ powers

theorem not_simply_connected : ¬ SimplyConnectedSpace (space actual) :=
  Loops.not_simple original_powers

theorem named_powers :
    Function.Injective (fun n : ℤ =>
      (FundamentalGroup.map (realize splitting.to).hom atPresentation original) ^ n) :=
  Loops.powers (homeo splitting).toHomotopyEquiv _ original_powers

theorem null (s : endsOf) : (realize (enlarge s)).hom.Nullhomotopic := by
  obtain ⟨_,h⟩ := Ribbon.Construction.contracts p s seamless (Nat.le_of_eq two_branches.symm)
  exact null_fixed h

theorem padded (s : endsOf) :
    (realize (splitting.to.thenMap (enlarge s))).hom.Nullhomotopic := by
  rw [realize_comp]
  exact (null s).comp_left _

theorem vanishes (s : endsOf) (x : space actual) (g : FundamentalGroup (space actual) x) :
    FundamentalGroup.map (realize (splitting.to.thenMap (enlarge s))).hom x g = 1 :=
  Loops.null (padded s) g

/-- The original and labelled loops have infinite order. One substitution
of height eleven simultaneously kills the whole fundamental group at
every basepoint and the entire integral first homology group. -/
theorem example_10_2 :
    Function.Injective (fun n : ℤ => original ^ n) ∧
    Function.Injective (fun n : ℤ =>
      (FundamentalGroup.map (realize splitting.to).hom atPresentation original) ^ n) ∧
    Ribbon.Construction.size p = 11 ∧
    ∃ s : endsOf,
      (realize (splitting.to.thenMap (enlarge s))).hom.Nullhomotopic ∧
      (∀ x (g : FundamentalGroup (space actual) x),
        FundamentalGroup.map (realize (splitting.to.thenMap (enlarge s))).hom x g = 1) ∧
      (∀ u, Integral.push (splitting.to.thenMap (enlarge s)) u = 0) := by
  obtain ⟨s⟩ := Ribbon.Construction.choose p seamless (Nat.le_of_eq two_branches.symm)
  exact ⟨original_powers,named_powers,Cells.Plane.SquareExample.length,
    s,padded s,vanishes s,fun u => (Integral.push_seq _ _ u).trans (killed s _)⟩

end SquareLoop

end
end WeakUnits.Geometry
