module
public import Geometry.CirclePullback
public import Geometry.IntegralSquareTheorem

@[expose] public section

/-! # The realized class lies in Mathlib singular homology via the realization unit -/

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

abbrev H (U : TopCat.{0}) := (IntegralChains.singular R 1).obj U

def homologyIso (U : TopCat.{0}) : hom R (Geometry.singular U) ≅ H R U :=
  (SSet.homologyFunctor R 1).mapIso (Geometry.counit (TopCat.toSSet.obj U))

def toSingular (X : Pasting.Simp) : hom R X ⟶ H R (space X) :=
  SSet.homologyMap (sSetTopAdj.unit.app (diagram X)) R 1

theorem adj_unit (X : Pasting.Simp) :
    arrow (universal X) ≫ (Geometry.counit (TopCat.toSSet.obj (space X))).hom =
      sSetTopAdj.unit.app (diagram X) := by
  change targetEquiv _ _ ((targetEquiv _ _).symm
    ((sSetTopAdj.homEquiv (diagram X) (space X)) (𝟙 _))) = _
  erw [Equiv.apply_symm_apply,Adjunction.homEquiv_unit,CategoryTheory.Functor.map_id,Category.comp_id]

theorem square (a : H₁ X) :
    ofClass R a ≫ toSingular R X =
      ofClass R (push (universal X) a) ≫ (homologyIso R (space X)).hom := by
  unfold toSingular
  erw [← adj_unit,SSet.homologyMap_comp,← Category.assoc,← IntegralChains.natural]
  rfl

theorem natural_map (f : Pasting.Map X Y) :
    SSet.homologyMap (arrow f) R 1 ≫ toSingular R Y =
      toSingular R X ≫ (IntegralChains.singular R 1).map (realize f) := by
  change _ = toSingular R X ≫ SSet.homologyMap (TopCat.toSSet.map (realize f)) R 1
  unfold toSingular
  erw [← SSet.homologyMap_comp,← SSet.homologyMap_comp]
  exact congrArg (fun t => SSet.homologyMap t R 1) (sSetTopAdj.unit.naturality (arrow f))

def evaluate (w : Cocycle X) : H R (space X) ⟶ R :=
  (homologyIso R (space X)).inv ≫ IntegralChains.pair R (expansion w)

theorem evaluate_class (w : Cocycle X) (a : H₁ X) :
    ofClass R a ≫ toSingular R X ≫ evaluate R w = w.pair a • 𝟙 R := by
  rw [← Category.assoc,square,evaluate,Category.assoc,Iso.hom_inv_id_assoc,
    IntegralChains.evaluate_pair,periods]

def realized (a : Integral.Primitive X) : Retract R (H R (space X)) where
  i := ofClass R (cls a.cycle) ≫ toSingular R X
  r := evaluate R a.cocycle
  retract := by rw [Category.assoc,evaluate_class,a.period,one_zsmul]

end Period

end
end WeakUnits.Geometry.IntegralPath
