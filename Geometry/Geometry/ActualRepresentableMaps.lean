module
public import Geometry.YonedaBinaryMap

@[expose] public section

/-! # Mapping out of the actual positive representable and its subpresheaf -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Inert
variable {C : Theta.Cat} {W : Wide C} {d : ℕ}
open Pasting (KanObject HEquiv)
open PureSite
variable {x : Pos W} {A : Part (yo (C := Augmented.cat W) (some x))}
open Diagrams.Families (tensorValue tensorMap)
variable {F G T : PositiveDiagram W} {K L : SSet.{0}}

def parameterIso (u : F ≅ G) (K : SSet.{0}) : tensorValue F K ≅ tensorValue G K where
  hom := tensorMap u.hom (𝟙 K)
  inv := tensorMap u.inv (𝟙 K)
  hom_inv_id := by
    change tensorMap (u.hom ≫ u.inv) (𝟙 K) = _
    rw [u.hom_inv_id]
    rfl
  inv_hom_id := by
    change tensorMap (u.inv ≫ u.hom) (𝟙 K) = _
    rw [u.inv_hom_id]
    rfl

theorem noExtra (A : Part (yo (C := Augmented.cat W) (some x))) : Concrete.NoExtra A :=
  fun f _ => nomatch f

abbrev allMaps (x : Pos W) (T : PositiveDiagram W) :=
  Mapping (full (yo (C := Augmented.cat W) (some x))) T

def onDisk (x : Pos W) (T : PositiveDiagram W) (K : SSet.{0}) :
    (K ⟶ allMaps x T) ≃ (tensorValue (disk x) K ⟶ T) :=
  (represent (noExtra _) T K).trans (Iso.homCongr (parameterIso (fullIso x) K) (Iso.refl T))

theorem onDisk_param (u : K ⟶ allMaps x T) (v : L ⟶ K) :
    onDisk x T L (v ≫ u) = tensorMap (𝟙 (disk x)) v ≫ onDisk x T K u := rfl

theorem onDisk_restrict (u : K ⟶ allMaps x T)
    (A : Part (yo (C := Augmented.cat W) (some x))) :
    represent (noExtra A) T K (u ≫ restrictTo (top A) T) =
      tensorMap (actualInclusion (face A)) (𝟙 K) ≫ onDisk x T K u := rfl

end Inert
end
end WeakUnits.Geometry.Sites
