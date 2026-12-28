module
public import Geometry.TransportedVertices
public import Geometry.QuasiHomSets

@[expose] public section

/-! # Mapping spaces of the quasicategorical localization at the original objects -/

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

abbrev quasiVertex (x : C.Obj) : (quasi C) _⦋0⦌ := vertex x

abbrev quasiMaps (x y : C.Obj) := MappingSpace (quasi C) (quasiVertex x) (quasiVertex y)

abbrev intermediate (x y : C.Obj) := Maps (diagonalVertices (endpoints x y))

def segalLeg (x y : C.Obj) : HomSpace x y ⟶ intermediate x y :=
  throughDiagonal (CSS.isComplete C).fibrant (endpoints x y)

def quasiLeg (x y : C.Obj) : quasiMaps x y ⟶ intermediate x y :=
  fromHorizontal (endpoints x y)

def intoArrows (x y : C.Obj) :
    quasiMaps x y ⟶ SimplicialHo.diagrams Δ[1] (quasi C) :=
  includeMaps (rowVertices (endpoints x y))

theorem quasiMaps_pullback (x y : C.Obj) :
    IsPullback (intoArrows x y) (Limits.terminal.from _)
      (Rectangular.endpoints (quasi C))
      (Rectangular.pointPair (X := quasi C) (quasiVertex x) (quasiVertex y)) :=
  Rectangular.endpoint_pullback (rowVertices (endpoints x y))

theorem mapping_space_comparison (x y : C.Obj) :
    SSet.KanComplex (HomSpace x y) ∧ SSet.KanComplex (quasiMaps x y) ∧
    SSet.KanComplex (intermediate x y) ∧ Detected (segalLeg x y) ∧ Detected (quasiLeg x y) :=
  Rectangular.compare_fibres (CSS.isComplete C) (endpoints x y)

theorem induced_endpoints (F : RelFun C D) (x y : C.Obj) :
    nextTuple (CSS.induced F) (endpoints x y) = endpoints (F.obj x) (F.obj y) :=
  (MG.sent_ends (CSS.induced F) (vertex x) (vertex y)).trans
    (congrArg₂ (@MG.endsOf (CSS.presentation D))
      (MG.on_objects F (identities C) (identities D) x)
      (MG.on_objects F (identities C) (identities D) y))

def quasiOnMaps (F : RelFun C D) (x y : C.Obj) :
    quasiMaps x y ⟶ quasiMaps (F.obj x) (F.obj y) :=
  sendMaps (inducedQuasi F) (rowVertices (endpoints x y))
    (rowVertices (endpoints (F.obj x) (F.obj y))) (induced_endpoints F x y)

def between (F : RelFun C D) (x y : C.Obj) :
    intermediate x y ⟶ intermediate (F.obj x) (F.obj y) :=
  sendDiagonal (CSS.induced F) _ _ (induced_endpoints F x y)

end
end WeakUnits.Geometry.Localization
