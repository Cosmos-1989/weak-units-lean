module
public import Geometry.HorizontalRepresentatives
public import Geometry.QuasiMappingNaturality

@[expose] public section

/-! # Identification of components and the images of individual arrows -/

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

open SSet (π₀ mapπ₀ mapπ₀_comp_apply)

/-- The component correspondence is induced by the full comparison of spaces. -/
def toArrowComponents (x y : C.Obj) :
    π₀ (HomSpace x y) ≃ π₀ (quasiMaps x y) :=
  let c := (mapping_space_comparison x y).2.2.2
  (Equiv.ofBijective _ c.1.simplicial).trans (Equiv.ofBijective _ c.2.simplicial).symm

theorem components_commute (x y : C.Obj) (p : π₀ (HomSpace x y)) :
    mapπ₀ (quasiLeg x y) (toArrowComponents x y p) = mapπ₀ (segalLeg x y) p :=
  (Equiv.ofBijective _ (mapping_space_comparison x y).2.2.2.2.simplicial).apply_symm_apply _

def originalArrow (x y : C.Obj) (z : (HomSpace x y) _⦋0⦌) : (quasiMaps x y) _⦋0⦌ :=
  Rectangular.asHorizontal (endpoints x y) z

theorem originalArrow_value (x y : C.Obj) (z : (HomSpace x y) _⦋0⦌) :
    ((originalArrow x y z).val : Rectangular.Grid (quasi C) 1 0).app
      (Delta.ident 1) (Delta.drop 1) = z.val :=
  Rectangular.horizontal_value (endpoints x y) z

theorem components_mk (x y : C.Obj) (z : (HomSpace x y) _⦋0⦌) :
    toArrowComponents x y (π₀.mk z) = π₀.mk (originalArrow x y z) := by
  apply (mapping_space_comparison x y).2.2.2.2.simplicial.1
  rw [components_commute,SSet.mapπ₀_mk,SSet.mapπ₀_mk]
  exact congrArg (π₀.mk (X := intermediate x y))
    (Rectangular.comparison_on_points (CSS.isComplete C).fibrant (endpoints x y) z).symm

theorem components_natural (F : RelFun C D) (x y : C.Obj) (p : π₀ (HomSpace x y)) :
    toArrowComponents (F.obj x) (F.obj y) (mapπ₀ (onHom F x y) p) =
      mapπ₀ (quasiOnMaps F x y) (toArrowComponents x y p) := by
  apply (mapping_space_comparison (F.obj x) (F.obj y)).2.2.2.2.simplicial.1
  rw [components_commute,← mapπ₀_comp_apply,← mapπ₀_comp_apply,
    (mapping_squares F x y).1,(mapping_squares F x y).2,
    mapπ₀_comp_apply,mapπ₀_comp_apply,components_commute]

def arrowHom (x y : C.Obj) :
    π₀ (quasiMaps x y) ≃ (quasiImage x ⟶ quasiImage y) :=
  (toArrowComponents x y).symm.trans (quasiHom x y)

theorem arrowHom_commutes (x y : C.Obj) (p : π₀ (HomSpace x y)) :
    arrowHom x y (toArrowComponents x y p) = quasiHom x y p :=
  congrArg (quasiHom x y) ((toArrowComponents x y).symm_apply_apply p)

theorem arrowHom_natural (F : RelFun C D) (x y : C.Obj) (p : π₀ (quasiMaps x y)) :
    (SSet.mapHomotopyCategory (inducedQuasi F)).map (arrowHom x y p) ≫
      eqToHom (quasiImage_map F y) = eqToHom (quasiImage_map F x) ≫
        arrowHom (F.obj x) (F.obj y) (mapπ₀ (quasiOnMaps F x y) p) := by
  obtain ⟨q,rfl⟩ := (toArrowComponents x y).surjective p
  rw [← components_natural,arrowHom_commutes,arrowHom_commutes,map_quasiHom]

end
end WeakUnits.Geometry.Localization
