module
public import Geometry.StandardEquivalences
public import Geometry.RealizedComponents
public import Geometry.SmallZeroType

@[expose] public section

/-! # Naturality of the quotient topology on components of Mathlib realizations -/
namespace WeakUnits.Geometry.RealizedClasses
open CategoryTheory Opposite SSet
open scoped Simplicial
noncomputable section
def paths : TopCat.{0} ⥤ TopCat.{0} where
  obj X := TopCat.of (ZerothHomotopy X)
  map f := TopCat.ofHom ⟨Based.components f.hom,Based.continuous_components f.hom⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective (X := X) x
    rfl
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective (X := X) x
    rfl

def discrete (K : SSet.{0}) :
    ComponentsOfSpace.labels (fromSet K) ≃ₜ TopCat.discrete.obj (π₀ K) where
  toEquiv := Small.components K
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

def classes (K : SSet.{0}) :
    ZerothHomotopy (SSet.toTop.obj K) ≃ₜ TopCat.discrete.obj (π₀ K) :=
  ((Based.componentIso (Standard.presentation K).symm.toHomotopyEquiv).trans
    (ComponentsOfSpace.homeomorphism (fromSet K))).trans (discrete K)

theorem natural {K L : SSet.{0}} (g : K ⟶ L) (x : ZerothHomotopy (SSet.toTop.obj K)) :
    classes L (Based.components (SSet.toTop.map g).hom x) =
      mapπ₀ g (classes K x) := by
  obtain ⟨z,rfl⟩ := ZerothHomotopy.mk_surjective x
  let w := (Standard.presentation K).symm z
  have e : (Standard.presentation L).symm (SSet.toTop.map g z) = realize (extract g) w :=
    (Standard.presentation L).symm_apply_eq.mpr
      ((Standard.presentation_natural g w).trans
        (congrArg (SSet.toTop.map g) ((Standard.presentation K).apply_symm_apply z))).symm
  change Small.components L (ComponentsOfSpace.homeomorphism (fromSet L)
    (.mk ((Standard.presentation L).symm (SSet.toTop.map g z)))) =
      mapπ₀ g (Small.components K (ComponentsOfSpace.homeomorphism (fromSet K) (.mk w)))
  rw [e,← Based.components_mk (realize (extract g)).hom,ComponentsOfSpace.natural]
  generalize ComponentsOfSpace.homeomorphism (fromSet K) (.mk w) = t
  exact Quotient.inductionOn t (fun _ => rfl)

def comparison : SSet.toTop.{0} ⋙ paths ≅ SSet.π₀Functor ⋙ TopCat.discrete :=
  NatIso.ofComponents (fun K => TopCat.isoOfHomeo (classes K))
    (fun {_ _} g => ConcreteCategory.hom_ext _ _ (natural g))

end
end WeakUnits.Geometry.RealizedClasses
