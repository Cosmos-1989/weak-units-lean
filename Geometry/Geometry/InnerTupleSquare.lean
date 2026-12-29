module
public import Geometry.InnerVertexProduct

@[expose] public section

/-! # Fixed tuples as pullbacks of the inner vertex fibration -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits
open scoped Simplicial
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open WeakUnits.Geometry.Sites.Recognition (model acyclic)
open Presented (fibrantDiagrams)
variable {I : Theta.Cat} {A B : Full I} (Y : Full (delta I)) {m : ℕ}

variable (z : Tuple.Points (read Y) m)

abbrev fibre := simplicial (Tuple.fibre (read Y) z)
abbrev includeFibre : fibre Y z ⟶ row Y m := transform (Tuple.forget (read Y) z)

def constant (j : Fin (m+1)) : ⊤_ (Full I) ⟶ row Y 0 :=
  maps _ _ (Tuple.point _ (read Y) (z j))

def tuplePoint : ⊤_ (Full I) ⟶ vertices Y m := Pi.lift (constant Y z)

theorem coordinate (j : Fin (m+1)) : tuplePoint Y z ≫ proj Y m j = constant Y z j := by
  simp [tuplePoint,proj]

theorem strict : IsPullback (includeFibre Y z) (terminal.from (fibre Y z))
    (evaluate Y m) (tuplePoint Y z) := by
  apply IsPullback.mk'
  · apply Pi.hom_ext
    intro j
    rw [Category.assoc,evaluate_node,Category.assoc,coordinate]
    exact read_injective (Tuple.forget_point (Transform.id (Tuple.fibre (read Y) z)) j)
  · intro T u v e _
    apply read_injective
    exact Transform.ext fun x _ t =>
      Subtype.ext (congrArg (fun a => (Transform.val (readMap a) x).app t) e)
  intro T u v e
  have c (j : Fin (m+1)) : (readMap u).thenMap (Tuple.atVertex (read Y) j) =
      Tuple.point (read T) (read Y) (z j) := by
    have h := congrArg (· ≫ proj Y m j) e
    rw [Category.assoc,evaluate_node,Category.assoc,coordinate] at h
    exact congrArg readMap h
  exact ⟨maps _ _ (Tuple.factor (readMap u) z c),rfl,Subsingleton.elim _ _⟩

theorem fixed_fibrant (h : Fibrant Y) : Fibrant (fibre Y z) :=
  (fibrant_iff _).mpr (Tuple.injective ((fibrant_iff _).mp h) z)

end
end WeakUnits.Geometry.Sites.InnerTuples
