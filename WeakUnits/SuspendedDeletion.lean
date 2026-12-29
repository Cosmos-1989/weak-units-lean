module
public import WeakUnits.TerminalColumnDeletion

@[expose] public section

/-! # A single deletion in a suspended column leaves all other generating globes intact -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

variable {m : Nat} {a b : Fin m → (theta n).Obj} {i : Fin m}

theorem lost_in_column {U : Shape (theta n)} {j : Fin U.len}
    {f : (theta n).hom g (U.slot j)} (u : Lowered (yo (U.slot j)) f) :
    Lowered (n := n+1) (yo U) (edge j f) := by
  obtain ⟨w,p,r,l,hr,e⟩ := decompose (S := Support.thetaSystem n) (X := yo (U.slot j)) f
  unfold Lowered at u
  rw [reduced l hr e] at u
  change (theta n).hom w (U.slot j) at r
  change (theta n).mul p r = _ at e
  rw [← e,← up_edge (X := U) p j r]
  obtain ⟨t,k⟩ := l
  exact drop (n := n+1) (X := yo U) (d := up p)
    ⟨up t,(up_mul t p).trans ((congrArg up k).trans (up_unit _))⟩
    (by rw [suspended_size,suspended_size]; omega) (edge j r)

theorem unchanged_inert {p : (theta n).hom x y} (e : x = y ∧ HEq p ((theta n).unit x)) :
    (Support.thetaSystem n).inert p := by
  obtain ⟨rfl,h⟩ := e
  rw [eq_of_heq h]
  exact (Support.thetaSystem n).inert_id _

theorem remove_inner (p : ∀ j, (theta n).hom (a j) (b j)) (i : Fin m)
    (h : ∀ j, Split (p j))
    (s : ∀ j, j ≠ i → a j = b j ∧ HEq (p j) ((theta n).unit (a j)))
    {f : (theta n).hom g (a i)} (r : Removes f (p i)) :
    Removes (n := n+1) (edge (X := ⟨m,a⟩) i f) (cols p) := by
  have u : Split (C := wreath (theta n)) (cols p) := by
    let t := fun j => (h j).choose
    refine ⟨cols t,?_⟩
    change mul (cols t) (cols p) = unit _
    rw [cols_mul]
    exact cols_eq _ rfl (fun j _ => (h j).choose_spec)
  refine ⟨.inner p i r.step s,u,column_size i r.rank (fun j e => (s j e).1),?_,?_⟩
  · change Lowered (n := n+1) (yo (⟨m,b⟩ : Shape (theta n))) (mul (edge i f) (cols p))
    rw [edge_comp u (j := i) (self i) f]
    exact lost_in_column r.lost
  intro t l ht hl e
  rcases globe_cases t ht with rfl|⟨w,hw,rfl⟩
  · exact (point_survives (n := n+1) (cols p) l e).elim
  obtain ⟨j,q,hq,rfl⟩ := inert_single (Support.thetaSystem n) hl
  have v : Lowered (yo (b j)) ((theta n).mul q (p j)) :=
    inner_lost (U := ⟨m,a⟩) (V := ⟨m,b⟩) (p := cols p) u (k := j) (j := j) (self j) hw hq e
  by_cases m : j = i
  · subst j
    obtain ⟨rfl,d⟩ := r.only q hw hq v
    cases eq_of_heq d
    exact ⟨rfl,HEq.rfl⟩
  exact ((lowered_iff _).mp v (inert_nd
    ((Support.thetaSystem n).inert_mul hq (unchanged_inert (s j m))))).elim

end Quotients
end
end WeakUnits.Theta.Dimension
