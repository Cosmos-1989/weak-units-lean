module
public import Geometry.EndpointMappingSpace

@[expose] public section

/-! # Transport of the comparison under a specified equality of endpoint tuples -/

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

def sendMaps (f : X ⟶ Y) (x : Vertices X m) (y : Vertices Y m)
    (e : images f x = y) : Maps x ⟶ Maps y := by
  subst y
  exact applyMap f x

theorem sendMaps_natural (f : X ⟶ Y) (x : Vertices X m) (y : Vertices Y m)
    (e : images f x = y) :
    sendMaps f x y e ≫ includeMaps y = includeMaps x ≫ (ihom Δ[m]).map f := by
  subst y
  exact include_natural f x

theorem sendMaps_detected [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (h : Categorical f) (x : Vertices X m) (y : Vertices Y m)
    (e : images f x = y) : Detected (sendMaps f x y e) := by
  subst y
  exact applyMap_detected h x

def sendDiagonal (f : Hom A B) (a : Tuple A m) (b : Tuple B m)
    (e : nextTuple f a = b) :
    Maps (diagonalVertices a) ⟶ Maps (diagonalVertices b) := by
  subst b
  exact postDiagonal f a

theorem compared_squares (h : Fibrant A) (k : Fibrant B)
    (f : Hom A B) (a : Tuple A m) (b : Tuple B m) (e : nextTuple f a = b) :
    (alongTuple f a b e ≫ throughDiagonal k b =
      throughDiagonal h a ≫ sendDiagonal f a b e) ∧
    (sendMaps (horizontalMap f) (rowVertices a) (rowVertices b) e ≫ fromHorizontal b =
      fromHorizontal a ≫ sendDiagonal f a b e) := by
  subst b
  exact ⟨through_natural h k f a,horizontal_natural f a⟩

theorem alongTuple_matched (f : Hom A B) {x y : MG.Object A} {u v : MG.Object B}
    (h : f.app x = u) (k : f.app y = v)
    (e : nextTuple f (MG.endsOf x y) = MG.endsOf u v) :
    alongTuple f (MG.endsOf x y) (MG.endsOf u v) e =
      Large.induced (MG.matched f h k) := by
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  exact alongTuple_val f _ _ e z

end
end WeakUnits.Geometry.Rectangular
