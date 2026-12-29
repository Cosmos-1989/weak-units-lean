module
public import Geometry.FamilyWeakEquivalences
public import Geometry.OrdinaryCategories
public import Mathlib.CategoryTheory.Comma.Over.Basic

@[expose] public section

/-! # The relative category of all Mathlib simplicial sets over a given base -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections
open Theta.Bisimplex.Total
variable {A B E S K L : Pasting.Simp}

local instance modelForSliceOfSpaces : ModelCategory SSet.{0} := model
open Ordinary (Relative RelFun)


def slice (S : Pasting.Simp) : Relative.{1,0} where
  toCategory := Categories.read (Over (diagram S))
  weak f := WeakEquivalence f.left

theorem slice_laws (S : Pasting.Simp) : Rezk.WeakLaws (slice S) where
  compose {a b c f g} h k := by
    change WeakEquivalence f.left at h
    change WeakEquivalence g.left at k
    exact inferInstanceAs (WeakEquivalence (f.left ≫ g.left))
  cancel {a b c f g} h k := by
    change WeakEquivalence g.left at h
    change WeakEquivalence (f.left ≫ g.left) at k
    exact weakEquivalence_of_postcomp_of_fac (show f.left ≫ g.left = _ from rfl)

theorem slice_ids (S : Pasting.Simp) : Rezk.Kan.MG.Ids (slice S) :=
  fun X => inferInstanceAs (WeakEquivalence (𝟙 X.left))

def includeBundle (S : Pasting.Simp) : RelFun (bundles S) (slice S) where
  obj M := Over.mk (arrow M.map)
  map f := Over.homMk (arrow f.val) (congrArg arrow f.property)
  one _ := Over.OverMorphism.ext rfl
  mul _ _ := Over.OverMorphism.ext rfl
  weak f h := (weak_arrow f.val).mpr ((bundle_weak f).mp h)

open SSet.modelCategoryQuillen (J)
open MorphismProperty (FunctorialFactorizationData)

def factor : FunctorialFactorizationData J.{0}.rlp.llp J.rlp :=
  MorphismProperty.functorialFactorizationData _ _

theorem factor_weak (F : Arrow SSet.{0}) : WeakEquivalence (factor.i.app F) :=
  ((acyclic _).mp (factor.hi F)).2

theorem factor_fibration (F : Arrow SSet.{0}) : Fibration (factor.p.app F) :=
  (fibration _).mpr (factor.hp F)

end Sections
end
end WeakUnits.Geometry.KanQuillen
