module
public import Geometry.TransportedVertices
public import Geometry.HorizontalRepresentatives

@[expose] public section

/-! # One common retraction for every simplex dimension and every tuple of vertices -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open SegalFibre (strings push Detected detect_string)

open Large (encode decode simplex delta)
variable {P Q : SSet.{1}} {x : Vertices X m}

open CategoryTheory.Limits
open SimplicialHo (diagrams)

/-- Choose a strict retraction once for the whole complete Segal space. -/
def retractRow (h : CSS.Complete A) : diag A ⟶ horizontal A :=
  let _ := Underlying.underlying h
  (extend_horizontal h.fibrant (𝟙 _)).choose

theorem embed_retract (h : CSS.Complete A) : embed A ≫ retractRow h = 𝟙 _ :=
  let _ := Underlying.underlying h
  (extend_horizontal h.fibrant (𝟙 _)).choose_spec

theorem retract_tuple (h : CSS.Complete A) (a : Tuple A m) :
    images (retractRow h) (diagonalVertices a) = rowVertices a := by
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (embed_retract h) (op ⦋0⦌)) (a i)

def retractMaps (h : CSS.Complete A) (a : Tuple A m) :
    Maps (diagonalVertices a) ⟶ Maps (rowVertices a) :=
  sendMaps (retractRow h) _ _ (retract_tuple h a)

theorem fromHorizontal_retract (h : CSS.Complete A) (a : Tuple A m) :
    fromHorizontal a ≫ retractMaps h a = 𝟙 _ := by
  let _ := includeMaps_mono (rowVertices a)
  apply (cancel_mono (includeMaps (rowVertices a))).mp
  have e : retractMaps h a ≫ includeMaps (rowVertices a) =
      includeMaps (diagonalVertices a) ≫ (ihom Δ[m]).map (retractRow h) :=
    sendMaps_natural _ _ _ (retract_tuple h a)
  have l : fromHorizontal a ≫ includeMaps (diagonalVertices a) =
      includeMaps (rowVertices a) ≫ (ihom Δ[m]).map (embed A) :=
    include_natural _ _
  rw [Category.assoc,e,← Category.assoc,l,Category.assoc,← Functor.map_comp,embed_retract,
    CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]

/-- A direct comparison with the arrow object, without choosing separate
inverses for the individual mapping spaces. -/
def readHorizontal (h : CSS.Complete A) (a : Tuple A m) : strings A a ⟶ Maps (rowVertices a) :=
  throughDiagonal h.fibrant a ≫ retractMaps h a

theorem readHorizontal_zero (h : CSS.Complete A) (a : Tuple A m) (z : (strings A a) _⦋0⦌) :
    (readHorizontal h a).app (op ⦋0⦌) z = asHorizontal a z := by
  refine Eq.trans (congrArg ((retractMaps h a).app (op ⦋0⦌))
    (comparison_on_points h.fibrant a z).symm) ?_
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (fromHorizontal_retract h a) (op ⦋0⦌)) (asHorizontal a z)

end
end WeakUnits.Geometry.Rectangular
