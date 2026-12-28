module
public import Geometry.PrescribedVertices

@[expose] public section

/-! # The comparison on the full Kan complexes of simplices with fixed vertices -/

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

def rowVertices (a : Tuple A m) : Vertices (horizontal A) m := a

def diagonalVertices (a : Tuple A m) : Vertices (diag A) m :=
  images (embed A) (rowVertices a)

theorem diagonal_tuple (h : Fibrant A) (a : Tuple A m) :
    (fun i => (toDiagonal h).app (a i)) = asTuple (diagonalVertices a) := by
  funext i
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (rowIso (diag A)).hom_inv_id (op ⦋0⦌))
    ((toDiagonal h).app (a i))).symm

def throughDiagonal (h : Fibrant A) (a : Tuple A m) :
    strings A a ⟶ Maps (diagonalVertices a) :=
  alongTuple (toDiagonal h) a _ (diagonal_tuple h a)

def fromHorizontal (a : Tuple A m) :
    Maps (rowVertices a) ⟶ Maps (diagonalVertices a) :=
  applyMap (embed A) (rowVertices a)

/-- Both comparison maps are simplicial homotopy equivalences and induce
the indicated isomorphisms of homotopy groups after realization. -/
theorem compare_fibres (h : CSS.Complete A) (a : Tuple A m) :
    SSet.KanComplex (strings A a) ∧ SSet.KanComplex (Maps (rowVertices a)) ∧
    SSet.KanComplex (Maps (diagonalVertices a)) ∧
    Detected (throughDiagonal h.fibrant a) ∧ Detected (fromHorizontal a) := by
  let _ := quasi h
  let _ := Underlying.underlying h
  exact ⟨SegalFibre.kan h.fibrant _,maps_kan _,maps_kan _,
    alongTuple_detected (dk_toDiagonal h) _ _ _,
    applyMap_detected (categorical h.fibrant) _⟩

theorem throughDiagonal_val (h : Fibrant A) (a : Tuple A m) (z : (strings A a) _⦋n⦌)
    (d : Delta k m) (e : Delta k n) :
    (((throughDiagonal h a).app (op ⦋n⦌) z).val : Grid (diag A) m n).app d e =
      ULift.up (A.res (hor d) e z.val) := by
  unfold throughDiagonal
  rw [alongTuple_val]
  rfl

theorem fromHorizontal_val (a : Tuple A m) (z : (Maps (rowVertices a)) _⦋n⦌)
    (d : Delta k m) (e : Delta k n) :
    (((fromHorizontal a).app (op ⦋n⦌) z).val : Grid (diag A) m n).app d e =
      (embed A).app (op ⦋k⦌) ((z.val : Grid (horizontal A) m n).app d e) := by
  exact congrArg (fun t : Grid (diag A) m n => t.app d e)
    (applyMap_val (embed A) (rowVertices a) z)

end
end WeakUnits.Geometry.Rectangular
