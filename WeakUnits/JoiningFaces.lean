module
public import WeakUnits.SuspendedAmalgam
public import WeakUnits.HorizontalAmalgam
public import WeakUnits.FirstCollapse

@[expose] public section

/-! # The source and target inclusions of the common lower globe -/

namespace WeakUnits.Theta.Positive.PureSite.Binary
open Site Strings Collapse Collapse.Wreath Rect Joining
noncomputable section
variable {n : Nat}

abbrev seam (i : Fin n) := (Disks.pair n i).low

theorem dimension (n : Nat) (i : Fin n) : maximal n (seam i) i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨(0 : Fin 1),k.val,ih k,rfl⟩

def rim : (n : Nat) → (i : Fin n) → Bool → (theta n).hom (seam i) (topGlobe n).obj
  | 0, i, _ => Fin.elim0 i
  | n+1, i, b => Fin.cases
      (motive := fun j => (theta (n+1)).hom (seam j) (topGlobe (n+1)).obj)
      (if b then target (topGlobe n).obj else source (topGlobe n).obj)
      (fun j => Strings.up (rim n j b)) i

theorem rim_inert (n : Nat) (i : Fin n) (b) : (Support.thetaSystem n).inert (rim n i b) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases b <;> exact vertex_inert _ _ _
    change (Support.thetaSystem (n+1)).inert (Strings.up (rim n j b))
    rw [← Strings.single]
    exact edge_inert (ih j)

theorem input_succ (i : Fin n) (j : Fin 2) :
    input (n+1) i.succ j = Strings.up (input n i j) :=
  single _

end
end WeakUnits.Theta.Positive.PureSite.Binary
