module
public import Geometry.DirectHorizontalComparison
public import Geometry.QuasiMappingResults

@[expose] public section

/-! # A map from the Segal fibre to the arrow fibre with its value on every vertex -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open Rectangular (MappingSpace Maps rowVertices diagonalVertices fromHorizontal
  throughDiagonal includeMaps nextTuple sendMaps sendDiagonal)

open SSet (π₀ mapπ₀)

def readMapping (x y : C.Obj) : HomSpace x y ⟶ quasiMaps x y :=
  Rectangular.readHorizontal (CSS.isComplete C) (endpoints x y)

theorem readMapping_detected (x y : C.Obj) : Detected (readMapping x y) :=
  Rectangular.readHorizontal_detected (CSS.isComplete C) (endpoints x y)

theorem readMapping_vertex (x y : C.Obj) (z : (HomSpace x y) _⦋0⦌) :
    (readMapping x y).app (op ⦋0⦌) z = originalArrow x y z :=
  Rectangular.readHorizontal_zero (CSS.isComplete C) (endpoints x y) z

theorem readMapping_components (x y : C.Obj) (p : π₀ (HomSpace x y)) :
    mapπ₀ (readMapping x y) p = toArrowComponents x y p := by
  obtain ⟨z,rfl⟩ := π₀.mk_surjective p
  rw [SSet.mapπ₀_mk,readMapping_vertex,components_mk]

theorem readMapping_natural (F : RelFun C D) (x y : C.Obj) :
    Large.Path (onHom F x y ≫ readMapping (F.obj x) (F.obj y))
      (readMapping x y ≫ quasiOnMaps F x y) := by
  rw [← onHom_as_tuple]
  exact Rectangular.readHorizontal_natural (CSS.isComplete C) (CSS.isComplete D)
    (CSS.induced F) _ _ (induced_endpoints F x y)

theorem readMapping_hom (x y : C.Obj) (p : π₀ (HomSpace x y)) :
    arrowHom x y (mapπ₀ (readMapping x y) p) = quasiHom x y p := by
  rw [readMapping_components,arrowHom_commutes]

end
end WeakUnits.Geometry.Localization
