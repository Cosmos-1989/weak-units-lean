module
public import Geometry.HorizontalFibres

@[expose] public section

/-! # Strict naturality of the fibre comparison in the complete Segal space -/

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

variable {D E : Space.{1} 1}

theorem alongTuple_square {f : Hom A B} {g : Hom D E} {p : Hom A D} {q : Hom B E}
    {a : Tuple A m} {b : Tuple B m} {d : Tuple D m} {e : Tuple E m}
    (l : (fun i => f.app (a i)) = b) (r : (fun i => g.app (d i)) = e)
    (u : (fun i => p.app (a i)) = d) (v : (fun i => q.app (b i)) = e)
    (h : f.comp q = p.comp g) :
    alongTuple f a b l ≫ alongTuple q b e v = alongTuple p a d u ≫ alongTuple g d e r := by
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  let k := j.unop.len
  change ((alongTuple q b e v).app (op ⦋k⦌) ((alongTuple f a b l).app (op ⦋k⦌) z)).val =
    ((alongTuple g d e r).app (op ⦋k⦌) ((alongTuple p a d u).app (op ⦋k⦌) z)).val
  rw [alongTuple_val,alongTuple_val,alongTuple_val,alongTuple_val]
  exact congrArg (fun t : Hom A E => t.app z.val) h

abbrev nextTuple (f : Hom A B) (a : Tuple A m) : Tuple B m := fun i => f.app (a i)

theorem diagonal_vertices_natural (f : Hom A B) (a : Tuple A m) :
    images (onDiag f) (diagonalVertices a) = diagonalVertices (nextTuple f a) := by
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (embed_natural f).symm (op ⦋0⦌)) (a i)

theorem mapped_tuple (f : Hom A B) (a : Tuple A m) :
    (fun i => (map (onDiag f)).app (asTuple (diagonalVertices a) i)) =
      asTuple (diagonalVertices (nextTuple f a)) :=
  (asTuple_natural _ _).trans (congrArg asTuple (diagonal_vertices_natural f a))

def postDiagonal (f : Hom A B) (a : Tuple A m) :
    Maps (diagonalVertices a) ⟶ Maps (diagonalVertices (nextTuple f a)) :=
  alongTuple (map (onDiag f)) _ _ (mapped_tuple f a)

theorem through_natural (h : Fibrant A) (k : Fibrant B) (f : Hom A B) (a : Tuple A m) :
    push f a ≫ throughDiagonal k (nextTuple f a) = throughDiagonal h a ≫ postDiagonal f a :=
  alongTuple_square (f := f) (a := a) (b := nextTuple f a) rfl
    (mapped_tuple f a) (diagonal_tuple h a) (diagonal_tuple k _) (toDiagonal_natural h k f)

theorem horizontal_natural (f : Hom A B) (a : Tuple A m) :
    applyMap (horizontalMap f) (rowVertices a) ≫ fromHorizontal (nextTuple f a) =
      fromHorizontal a ≫ postDiagonal f a :=
  alongTuple_square (asTuple_natural (horizontalMap f) (rowVertices a))
    (mapped_tuple f a) (asTuple_natural (embed A) _) (asTuple_natural (embed B) _)
    (nerve_embed_natural f)

end
end WeakUnits.Geometry.Rectangular
