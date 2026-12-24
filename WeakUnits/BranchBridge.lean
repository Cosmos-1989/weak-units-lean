module
public import WeakUnits.BranchFronts

@[expose] public section

/-! # A connected vertical composite with branches on both sides has a crossing branch path -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

open Panel

theorem neighbouring (p : Vt x y z) (h : Seamless z) (a : 0 < k) (b : k < D.len x.tgt) :
    (toPort D x (k-1) ∧ toPort D x k) ∨ (fromPort D y (k-1) ∧ fromPort D y k) := by
  rcases nearOut D x _ a b with ⟨u,v,f,r⟩|j
  · rw [p.vertical.2.1] at b
    rcases nearIn D y _ a b with ⟨s,t,g,l⟩|w
    · have q := D.cut (p.vertical.2.1 ▸ f.horizontal.2 : H u.tgt v.tgt y.src)
        g.horizontal.1 (r.trans l.symm)
      obtain ⟨_,_,_,_,i⟩ := square_back f g p q.1 q.2
      exact (h i).elim
    exact .inr w
  exact .inl j

theorem bridge (p : Vt x y z) (h : Seamless z) (a : 0 < number D x) (b : 0 < number D y) :
    ∃ i, toPort D x i ∧ fromPort D y i := by
  apply Classical.byContradiction
  intro g
  have all (k) (q : k < D.len x.tgt) : toPort D x k ↔ toPort D x 0 := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      refine Iff.trans ?_ (ih (Nat.lt_of_succ_lt q))
      rcases neighbouring D p h (Nat.zero_lt_succ _) q with ⟨l,r⟩|⟨l,r⟩
      · exact ⟨fun _ => l,fun _ => r⟩
      exact ⟨fun t => (g ⟨_,t,r⟩).elim,fun t => (g ⟨_,t,l⟩).elim⟩
  obtain ⟨_,_,_,t,u⟩ := reaches D (branches D G) a
  obtain ⟨_,_,_,v,w⟩ := reaches D (branches D G) b
  have first := (all _ (bound D x t).2).mp ⟨_,_,t,u⟩
  exact g ⟨_,(all _ (p.vertical.2.1.symm ▸ (bound D y v).1)).mpr first,_,_,v,w⟩

def multiple (x : Tile G) := ∃ i j l, travel D x i j l ∧ 2 ≤ depth D l

theorem two_branches (x : Tile G) (h : Seamless x) (v : 2 ≤ number D x) : multiple D x := by
  revert h v
  refine Tile.induction (F := fun x => Seamless x → 2 ≤ number D x → multiple D x)
    ?_ (fun p _ _ h => (h p).elim) ?_ x
  · intro w g _ h
    simp only [number,Weight.single,branches] at h
    split at h <;> omega
  intro x y z p l r h v
  rw [number_add D p] at v
  unfold multiple
  rw [vertical D p]
  rcases Nat.eq_zero_or_pos (number D x) with a|a
  · obtain ⟨_,_,_,i,j⟩ := r (FullBand.through_right h p (FullBand.of_number a)) (by omega)
    obtain ⟨_,_,k⟩ := finish D x (p.vertical.2.1.symm ▸ (bound D y i).1)
    exact ⟨_,_,_,⟨_,_,_,k,i,rfl⟩,by rw [depth,append]; unfold depth at j; omega⟩
  rcases Nat.eq_zero_or_pos (number D y) with b|b
  · obtain ⟨_,_,_,i,j⟩ := l (FullBand.through_left h p (FullBand.of_number b)) (by omega)
    obtain ⟨_,_,k⟩ := start D y (p.vertical.2.1 ▸ (bound D x i).2)
    exact ⟨_,_,_,⟨_,_,_,i,k,rfl⟩,by rw [depth,append]; unfold depth at j; omega⟩
  obtain ⟨_,⟨_,_,u,j⟩,⟨_,_,t,k⟩⟩ := bridge D p h a b
  exact ⟨_,_,_,⟨_,_,_,u,t,rfl⟩,by rw [depth,append]; unfold depth at j k; omega⟩

end Paths

end
end WeakUnits.Cells.Plane
