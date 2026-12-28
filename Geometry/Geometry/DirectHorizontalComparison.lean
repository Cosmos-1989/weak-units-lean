module
public import Geometry.HorizontalRetraction
public import Geometry.HomotopyCancellation

@[expose] public section

/-! # A direct homotopy equivalence of mapping spaces, natural up to simplicial homotopy -/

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

abbrev mapData (x : Vertices X m) := Tamsamani.fibre (nerve X) (asTuple x)

theorem retract_equivalence (h : CSS.Complete A) (a : Tuple A m) :
    Large.IsHomotopyEquivalence (retractMaps h a) := by
  have r := (compare_fibres h a).2.2.2.2.homotopy
  refine ⟨fromHorizontal a,Large.retract_homotopy
    (A := mapData (rowVertices a)) (B := mapData (diagonalVertices a))
    (f := fromHorizontal a) (s := retractMaps h a) r (fromHorizontal_retract h a),?_⟩
  rw [fromHorizontal_retract]
  exact .refl _

theorem readHorizontal_detected (h : CSS.Complete A) (a : Tuple A m) :
    Detected (readHorizontal h a) :=
  Large.detect_composite (A := Tamsamani.fibre A a) (B := mapData (diagonalVertices a))
    (C := mapData (rowVertices a)) (f := throughDiagonal h.fibrant a) (p := retractMaps h a)
    (compare_fibres h a).2.2.2.1.homotopy (retract_equivalence h a)

theorem retract_natural (h : CSS.Complete A) (k : CSS.Complete B)
    (f : Hom A B) (a : Tuple A m) (b : Tuple B m) (e : nextTuple f a = b) :
    Large.Path (sendDiagonal f a b e ≫ retractMaps k b)
      (retractMaps h a ≫ sendMaps (horizontalMap f) (rowVertices a) (rowVertices b) e) := by
  apply Large.cancel_on_source (A := mapData (rowVertices a)) (B := mapData (diagonalVertices a))
    (C := mapData (rowVertices b)) (f := fromHorizontal a)
    (compare_fibres h a).2.2.2.2.homotopy
  erw [← Category.assoc,← (compared_squares h.fibrant k.fibrant f a b e).2,
    Category.assoc,fromHorizontal_retract,Category.comp_id,
    ← Category.assoc,fromHorizontal_retract,Category.id_comp]
  exact .refl _

theorem readHorizontal_natural (h : CSS.Complete A) (k : CSS.Complete B)
    (f : Hom A B) (a : Tuple A m) (b : Tuple B m) (e : nextTuple f a = b) :
    Large.Path (alongTuple f a b e ≫ readHorizontal k b)
      (readHorizontal h a ≫ sendMaps (horizontalMap f) (rowVertices a) (rowVertices b) e) := by
  rw [readHorizontal,readHorizontal,← Category.assoc,
    (compared_squares h.fibrant k.fibrant f a b e).1,Category.assoc,Category.assoc]
  exact Large.path_pre (A := mapData (diagonalVertices a)) (B := mapData (rowVertices b))
    (C := Tamsamani.fibre A a) (retract_natural h k f a b e) (throughDiagonal h.fibrant a)

end
end WeakUnits.Geometry.Rectangular
