module
public import Geometry.QuasiMappingSpaces

@[expose] public section

/-! # The induced maps on quasicategorical mapping spaces and the two comparison squares -/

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

theorem quasiOnMaps_canonical (F : RelFun C D) (x y : C.Obj) :
    quasiOnMaps F x y ≫ intoArrows (F.obj x) (F.obj y) =
      intoArrows x y ≫ (ihom Δ[1]).map (inducedQuasi F) :=
  Rectangular.sendMaps_natural (inducedQuasi F) (rowVertices (endpoints x y))
    (rowVertices (endpoints (F.obj x) (F.obj y))) (induced_endpoints F x y)

theorem onHom_as_tuple (F : RelFun C D) (x y : C.Obj) :
    Rectangular.alongTuple (CSS.induced F) (endpoints x y)
      (endpoints (F.obj x) (F.obj y)) (induced_endpoints F x y) = onHom F x y :=
  Rectangular.alongTuple_matched (CSS.induced F)
    (MG.on_objects F (identities C) (identities D) x)
    (MG.on_objects F (identities C) (identities D) y) _

theorem mapping_squares (F : RelFun C D) (x y : C.Obj) :
    (onHom F x y ≫ segalLeg (F.obj x) (F.obj y) = segalLeg x y ≫ between F x y) ∧
    (quasiOnMaps F x y ≫ quasiLeg (F.obj x) (F.obj y) = quasiLeg x y ≫ between F x y) := by
  rw [← onHom_as_tuple]
  exact Rectangular.compared_squares (CSS.isComplete C).fibrant
    (CSS.isComplete D).fibrant (CSS.induced F) _ _ (induced_endpoints F x y)

theorem quasiOnMaps_detected (h : SimplicialHo.Categorical (inducedQuasi F)) (x y : C.Obj) :
    Detected (quasiOnMaps F x y) := by
  let _ := isQuasi C
  let _ := isQuasi D
  exact Rectangular.sendMaps_detected h (rowVertices (endpoints x y))
    (rowVertices (endpoints (F.obj x) (F.obj y))) (induced_endpoints F x y)

theorem Comparison.quasiMaps (h : Comparison F G) :
    (∀ x y, Detected (quasiOnMaps F x y)) ∧ (∀ u v, Detected (quasiOnMaps G u v)) :=
  ⟨quasiOnMaps_detected h.categorical.1,quasiOnMaps_detected h.categorical.2⟩

end
end WeakUnits.Geometry.Localization
