module
public import Geometry.ChosenBoundary
public import WeakUnits.LiteralBoundary

@[expose] public section

/-! # The coproduct of the actual Mathlib component sets as the carrier of the top cells -/

namespace WeakUnits.Geometry.Sites.Skeleton.Exact
open CategoryTheory Opposite Limits SSet
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
noncomputable section
variable {n : ℕ} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))
open Prescribed (apex piece classify onComponents globe)

abbrev Carrier := Σ p : TopPair N, π₀ (piece a p)
abbrev Raw := (Prescribed.nerve a).obj (topGlobe (n+1)).obj

def cellTypes : Literal.Cells a ≃ Carrier a :=
  Equiv.sigmaCongrRight fun p => Small.components (piece a p)

def allCells : Carrier a ≃ Raw a :=
  (cellTypes a).symm.trans
    ((Equiv.ofBijective (Literal.assemble a) ⟨Literal.assemble_injective a,
      Literal.assemble_onto a⟩).trans
    ⟨(onComponents a).to.app,(onComponents a).inv.app,(onComponents a).left,
      (onComponents a).right⟩)

theorem cell_value (p : TopPair N) (u : π₀ (piece a p)) :
    allCells a ⟨p,u⟩ = (classify a p u).val := rfl

theorem include_value (p : TopPair N) (u : π₀ (piece a p)) :
    allCells a ⟨p,u⟩ = mapπ₀ (Prescribed.injection a p) u :=
  Prescribed.classify_value a p u

def entry : Literal.Entry (Raw a) where
  carrier := Carrier a
  read := allCells a
  write := (allCells a).symm
  restore := (allCells a).apply_symm_apply
  back := (allCells a).symm_apply_apply

def table : Literal.Table (Prescribed.nerve a) :=
  Literal.extend _ (Prescribed.lower a) _ (entry a)

def nerve := Literal.rename (table a)

theorem restriction : (nerve a).pull (Reduction.top n).i = N :=
  Literal.exact_below _ (Prescribed.lower a) _ _ (Literal.embedding n)

theorem topEq : table a (topGlobe (n+1)).obj = entry a :=
  Literal.newEntry _ _ _ _ (Literal.fresh n)

theorem top_cells : (nerve a).obj (topGlobe (n+1)).obj = Carrier a :=
  congrArg Literal.Entry.carrier (topEq a)

end
end WeakUnits.Geometry.Sites.Skeleton.Exact
