module
public import WeakUnits.FoldExpressions

@[expose] public section

/-! # The expression for every two-dimensional base and every active restriction -/

namespace WeakUnits.Interval.Stack.Label
open Theta Pasting Cutting Words Rewriting Rewriting.Marked.Register
variable {P : Rules} {Z : Three P} {A B : Category (Cell3 Z)}
    {T : Stack A B} {X Y : Board}
    (U : Direction A .vertical) (V : Direction B .horizontal) (q : Label T Y)

include U in
theorem row_expression (j : Fin Y.len) :
    Built (q.base.edge j) q.tile (row j)
      (fun s => (q.string j).all (fun l => s ⟨j,l⟩)) := by
  have h := U.interval (q.string j) (b₀ := q.tile)
    (P₀ := fun l t => t = ⟨j,l⟩)
    (v := fun k s => s ⟨j,k⟩)
    (fun k => Built.slot q.tile ⟨j,k⟩)
    (fun _ _ _ e d => eq_of_heq (Sigma.mk.inj (e.symm.trans d)).2)
    0 _ (Nat.zero_le _) (Nat.le_refl _)
  rw [base_edge]
  have e : row j = fun t => ∃ k : Fin (Shape.len (Y.slot j)),
      0 ≤ k.val ∧ k.val < Shape.len (Y.slot j) ∧ t = (⟨j,k⟩ : Place Y) := by
    funext ⟨l,x⟩
    apply propext
    constructor
    · intro u
      obtain rfl : l = j := u
      exact ⟨x,Nat.zero_le _,x.isLt,rfl⟩
    rintro ⟨k,_,_,u⟩
    exact congrArg Sigma.fst u
  rw [e]
  exact h

include U in
theorem line_expression (f : Hom X Y) (i : Place X) (j : Fin Y.len) :
    Built ((q.line f i).edge j) q.tile (taken T f i j)
      (fun s => q.across f i s j) := by
  let r := Hom.outer (T.enriched.pick f i.1 j)
  have h := U.interval (q.string j) (b₀ := q.tile)
    (P₀ := fun l t => t = ⟨j,l⟩)
    (v := fun k s => s ⟨j,k⟩)
    (fun k => Built.slot q.tile ⟨j,k⟩)
    (fun _ _ _ e d => eq_of_heq (Sigma.mk.inj (e.symm.trans d)).2)
    _ _ (r.mono _ _ (Nat.le_of_lt i.2.isLt) i.2.isLt (Nat.le_succ _)) (r.bound _ i.2.isLt)
  rw [line_edge]
  unfold taken
  simp only [Cross,and_assoc]
  exact h

include U V in
theorem combine_expression : Built q.base.total q.tile (fun _ => True) q.combine :=
  V.total q.base (P₀ := row)
    (v := fun j s => (q.string j).all (fun l => s ⟨j,l⟩))
    (fun j => q.row_expression U j) row_unique (fun _ => ⟨_,rfl⟩)

include U V in
theorem part_expression (f : Hom X Y) (i : Place X) :
    Built ((q.pull f).tile i) q.tile (Visits f i) (q.portion f i) := by
  rw [← q.line_outer f i,show Visits f i = _ from funext fun t =>
    propext (visits_iff T f i t)]
  simp only [Cross,and_assoc]
  exact V.interval (q.line f i) (P₀ := taken T f i)
    (v := fun j s => q.across f i s j)
    (fun j => q.line_expression U f i j) (taken_unique T f i) _ _ _ _

end WeakUnits.Interval.Stack.Label
