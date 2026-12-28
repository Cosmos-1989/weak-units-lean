module
public import Geometry.HorizontalFibreMaps

@[expose] public section

/-! # Compatibility on individual simplices in spatial degree zero -/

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

theorem vertex_restriction (a : Tuple A m) (z : (strings A a) _⦋0⦌) (i : Fin (m+1)) :
    cut (horizontal A) (Delta.point i) z.val = rowVertices a i := by
  refine (z.property i).trans ?_
  change A.res (hor (Delta.ident 0)) (Delta.drop 0) (a i) = a i
  rw [← Delta.to_zero (Delta.ident 0)]
  exact A.ident _

def asHorizontal (a : Tuple A m) (z : (strings A a) _⦋0⦌) :
    (Maps (rowVertices a)) _⦋0⦌ :=
  ⟨constantGrid (X := horizontal A) z.val,by
    intro i
    apply Grid.ext
    intro k d e
    change cut (horizontal A) (d.comp (Delta.point i)) z.val =
      cut (horizontal A) d (rowVertices a i)
    rw [← cut_comp,vertex_restriction a z]⟩

theorem comparison_on_points (h : Fibrant A) (a : Tuple A m) (z : (strings A a) _⦋0⦌) :
    (fromHorizontal a).app (op ⦋0⦌) (asHorizontal a z) =
      (throughDiagonal h a).app (op ⦋0⦌) z := by
  apply Subtype.ext
  apply Grid.ext
  intro k d e
  rw [Delta.to_zero e]
  refine (fromHorizontal_val a (asHorizontal a z) d (Delta.drop k)).trans ?_
  refine Eq.trans ?_ (throughDiagonal_val h a z d (Delta.drop k)).symm
  apply ULift.ext
  exact A.comp (hor (Delta.ident k)) (hor d) (Delta.drop k) (Delta.ident 0) z.val

theorem horizontal_value (a : Tuple A m) (z : (strings A a) _⦋0⦌) :
    ((asHorizontal a z).val : Grid (horizontal A) m 0).app (Delta.ident m) (Delta.drop m) =
      z.val :=
  cut_id (X := horizontal A) z.val

end
end WeakUnits.Geometry.Rectangular
