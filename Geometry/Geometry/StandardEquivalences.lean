module
public import Geometry.Transfer
public import Geometry.SiteTargets

@[expose] public section

/-! # Realization of mapping-space weak equivalences between Mathlib simplicial sets -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Standard
variable {X Y : SSet.{0}}

abbrev realizeSpace (X : SSet.{0}) := SSet.toTop.obj X

def presentation (X : SSet.{0}) : space (fromSet X) ≃ₜ realizeSpace X :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (counit X))

theorem presentation_natural (f : X ⟶ Y) (x : space (fromSet X)) :
    presentation Y (realize (extract f) x) =
      SSet.toTop.map f (presentation X x) := by
  have e : Geometry.arrow (extract f) ≫ (counit Y).hom = (counit X).hom ≫ f := rfl
  have v := congrArg SSet.toTop.map e
  rw [SSet.toTop.map_comp,SSet.toTop.map_comp] at v
  exact ConcreteCategory.congr_hom v x

def induced {f : X ⟶ Y} (h : Pasting.KanTest (extract f)) :
    ContinuousMap.HomotopyEquiv (realizeSpace X) (realizeSpace Y) :=
  ((presentation X).symm.toHomotopyEquiv.trans (equivalence h)).trans
    (presentation Y).toHomotopyEquiv

theorem map_eq {f : X ⟶ Y} (h : Pasting.KanTest (extract f)) :
    (induced h).toFun = (SSet.toTop.map f).hom := by
  apply ContinuousMap.ext
  intro x
  exact (presentation_natural f ((presentation X).symm x)).trans
    (congrArg (SSet.toTop.map f) ((presentation X).apply_symm_apply x))

def Equivalence (f : X ⟶ Y) : Prop :=
  ∃ E : ContinuousMap.HomotopyEquiv (realizeSpace X) (realizeSpace Y),
    E.toFun = (SSet.toTop.map f).hom

theorem of_test {f : X ⟶ Y} (h : Pasting.KanTest (extract f)) : Equivalence f :=
  ⟨induced h,map_eq h⟩

end Standard

end
end WeakUnits.Geometry
