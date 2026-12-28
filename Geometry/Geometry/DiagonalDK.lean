module
public import Geometry.TransportedVertices

@[expose] public section

/-! # Homotopy equivalences on all three terms of the fibre comparison -/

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

theorem diagonal_categorical (a : CSS.Complete A) (b : CSS.Complete B)
    {f : Hom A B} (h : Categorical (horizontalMap f)) : Categorical (onDiag f) := by
  apply Joyal.Marked.cancel_left (categorical a.fibrant)
  rw [← embed_natural]
  exact Joyal.Marked.test_comp h (categorical b.fibrant)

theorem diagonal_detected (a : CSS.Complete A) (b : CSS.Complete B)
    {f : Hom A B} (h : Categorical (horizontalMap f))
    (x : Tuple A m) (y : Tuple B m) (e : nextTuple f x = y) :
    Detected (sendDiagonal f x y e) := by
  let _ := quasi a
  let _ := quasi b
  subst y
  exact alongTuple_detected (dk_map (diagonal_categorical a b h)) _ _ (mapped_tuple f x)

theorem all_maps_detected (a : CSS.Complete A) (b : CSS.Complete B)
    {f : Hom A B} (h : Categorical (horizontalMap f))
    (x : Tuple A m) (y : Tuple B m) (e : nextTuple f x = y) :
    Detected (alongTuple f x y e) ∧
    Detected (sendDiagonal f x y e) ∧
    Detected (sendMaps (horizontalMap f) (rowVertices x) (rowVertices y) e) := by
  let _ := Underlying.underlying a
  let _ := Underlying.underlying b
  exact ⟨alongTuple_detected (MG.dk a b ((invertible_iff a b f).mpr h)) _ _ e,
    diagonal_detected a b h x y e,
    sendMaps_detected h (rowVertices x) (rowVertices y) e⟩

end
end WeakUnits.Geometry.Rectangular
