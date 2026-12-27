module
public import Geometry.DiagonalIntervals

@[expose] public section

/-! # A categorical equivalence from the horizontal row to the diagonal -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan hiding cut
open Tamsamani.Transfer (Part)
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

open Rezk.Kan.Embedding (diagonal along front includeRow place sample takeRow flatten sheet spread)
open Bisimplicial.Ho (horizontal horizontalMap)
open SimplicialHo (interval atBit Related Inverses Categorical Pair)
variable {A B C : Space.{1} 1} {X Y Z : SSet.{1}} {K L : Space.{1} 0}

theorem inverses (d : Fibrant A) : ∃ r, Inverses (embed A) r := by
  obtain ⟨s,l,h⟩ := Embedding.retract_row d
  exact ⟨(wrap A).inv ≫ Large.induced s,related_taken l d,
    Joyal.related_post (Joyal.related_pre (related_sample h d) (wrap A).inv) (wrap A).hom⟩

theorem categorical (d : Fibrant A) : Categorical (embed A) := by
  obtain ⟨_,h⟩ := inverses d
  exact h.categorical

theorem comparison (d : CSS.Complete A) : ∃ r, Pair (embed A) r := by
  obtain ⟨r,h⟩ := inverses d.fibrant
  exact ⟨r,h,Bisimplicial.Underlying.underlying d,quasi d⟩

theorem reflect (d : Fibrant A) (x : (horizontal A) _⦋1⦌) :
    IsoEdge (X := diag A) ((embed A).app _ x) ↔ IsoEdge (X := horizontal A) x := by
  obtain ⟨r,h⟩ := inverses d
  exact ⟨fun v => (Joyal.related_iff_isoEdge h.unit x).mpr (v.map r),fun v => v.map _⟩

theorem weak_diag (d : CSS.Complete A) (x : A.pt (1,()) 0) :
    MG.Weak A x ↔ IsoEdge (X := diag A) ((embed A).app _ x) :=
  (Bisimplicial.Underlying.weak_iff d (Joyal.edgeOf (X := horizontal A) x)).trans
    (reflect d.fibrant x).symm

def allMaps (d : Fibrant A) (X : SSet.{1}) :
    Hom A (nerve X) ≃ (diag A ⟶ X) where
  toFun := read
  invFun f := write f (respects d f)
  left_inv := write_read
  right_inv f := read_write f _

end
end WeakUnits.Geometry.Rectangular
