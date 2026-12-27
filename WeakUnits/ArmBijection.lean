module
public import WeakUnits.RenamedPaths

@[expose] public section

/-! # The all-arms minimum depends only on the occurrence-labelled order -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

namespace Rename
variable (f : ∀ w, G w → K w)

theorem forward (s : Simple (act f x)) (h : Ends D x α β) :
    Ends D (act f x) (send f α) (send f β) := by
  refine ⟨s,here f h.first,here f h.last,h.left,h.right,
    h.comparable.imp (congrArg (send f)) (earlier f),?_⟩
  intro c t
  have pc : Present (act f x) c := t.elim Earlier.first Earlier.last
  obtain ⟨d,m,rfl⟩ := (occurs f).mp pc
  exact h.unary_arm (t.imp (reflect f s m h.first) (reflect f s h.last m))

theorem backward (a : Present x α) (b : Present x β)
    (h : Ends D (act f x) (send f α) (send f β)) : Ends D x α β :=
  ⟨simple f h.simple,a,b,h.left,h.right,
   h.comparable.imp (injective f h.simple a b) (reflect f h.simple a b),
   fun _ t => h.unary_arm (t.imp (earlier f) (earlier f))⟩

theorem same (s : Simple (act f x)) (a : Present x α) (b : Present x β) :
    total D (act f x) (send f α) (send f β) = total D x α β := by
  unfold total
  rw [weights]
  apply congruent
  intro c u
  have t : Shield.Arm D (act f x) (send f α) (send f β) (send f c) ↔ Shield.Arm D x α β c :=
    ⟨fun h => h.imp (reflect f s u a) (reflect f s b u),
     fun h => h.imp (earlier f) (earlier f)⟩
  by_cases h : Shield.Arm D x α β c
  · exact (ite_eq_left (t.mpr h)).trans (ite_eq_left h).symm
  exact (ite_eq_right (mt t.mp h)).trans (ite_eq_right h).symm

theorem cost_eq (D : Widths U) (s : Simple (act f x)) : least D (act f x) = least D x := by
  have e : number D (act f x) = number D x := weights f (branches D K) x
  rcases Nat.eq_zero_or_pos (number D x) with h|h
  · rw [no_branches (e.trans h),no_branches h]
  apply Nat.le_antisymm
  · obtain ⟨a,b,t,r⟩ := optimum (simple f s) h
    rw [r,← same f s t.first t.last]
    exact least_le (forward f s t)
  obtain ⟨a,b,t,r⟩ := optimum s (Nat.lt_of_lt_of_eq h e.symm)
  obtain ⟨u,p,rfl⟩ := (occurs f).mp t.first
  obtain ⟨v,q,rfl⟩ := (occurs f).mp t.last
  rw [r,same f s p q]
  exact least_le (backward f p q t)

end Rename
end
end WeakUnits.Cells.Plane.Paths.Arms
