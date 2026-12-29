module
public import WeakUnits.SuspendedDeletion

@[expose] public section

/-! # An elementary degeneracy at any specified maximal positive generator -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

theorem at_position {m : Nat} {a : Fin m → (theta n).Obj} {i : Fin m}
    {f : (theta n).hom g (a i)} {p : (theta n).hom (a i) y}
    (h : Removes f p) :
    ∃ (v : (theta (n+1)).Obj) (q : (theta (n+1)).hom (⟨m,a⟩ : Shape (theta n)) v),
      Removes (n := n+1) (edge (X := ⟨m,a⟩) i f) q := by
  have local_step (j : Fin m) :
      ∃ (t : (theta n).Obj) (r : (theta n).hom (a j) t),
        Split r ∧ (∀ e : i = j, Removes (e ▸ f) r) ∧
          (j ≠ i → a j = t ∧ HEq r ((theta n).unit (a j))) := by
    by_cases l : j = i
    · subst j
      exact ⟨y,p,h.split,fun _ => h,fun ne => (ne rfl).elim⟩
    exact ⟨_,(theta n).unit (a j),⟨_,(theta n).left _⟩,fun e => (l e.symm).elim,
      fun _ => ⟨rfl,HEq.rfl⟩⟩
  let b := fun j => (local_step j).choose
  let r := fun j => (local_step j).choose_spec.choose
  have facts := fun j => (local_step j).choose_spec.choose_spec
  exact ⟨⟨m,b⟩,cols r,remove_inner r i (fun j => (facts j).1)
    (fun j => (facts j).2.2) ((facts i).2.1 rfl)⟩

theorem positive_maximal (f : (theta n).hom g x) (hg : (Support.thetaSystem n).globe g)
    (hm : Maximal f) (h : 0 < (Support.thetaSystem n).size x) :
    0 < (Support.thetaSystem n).size g := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 h).elim
  | succ n =>
    change Shape (theta n) at x g
    rcases globe_cases g hg with rfl|⟨a,_,rfl⟩
    · change 0 < Support.Wreath.size (Support.thetaSystem n) x at h
      have e := empty_of_vertex (U := x) hm
      unfold Support.Wreath.size at h
      rw [e] at h
      exact (Nat.lt_irrefl 0 h).elim
    rw [suspended_size]
    exact Nat.zero_lt_succ _

theorem delete (f : (theta n).hom g x) (hg : (Support.thetaSystem n).globe g)
    (hf : (Support.thetaSystem n).inert f) (hm : Maximal f)
    (h : 0 < (Support.thetaSystem n).size g) :
    ∃ (y : (theta n).Obj) (p : (theta n).hom x y), Removes f p := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 h).elim
  | succ n ih =>
    change Shape (theta n) at x g
    rcases globe_cases g hg with rfl|⟨a,ha,rfl⟩
    · exact (Nat.lt_irrefl 0 h).elim
    obtain ⟨i,b,u,rfl⟩ := inert_single (Support.thetaSystem n) hf
    by_cases e : (Support.thetaSystem n).size (x.slot i) = 0
    · exact ⟨_,shorten x i,remove_terminal i e u⟩
    have m : Maximal b := lower_maximal (U := x) hm
    obtain ⟨y,p,t⟩ := ih b ha u m (positive_maximal b ha m (Nat.pos_of_ne_zero e))
    exact at_position (a := x.slot) (i := i) t

end Quotients
end
end WeakUnits.Theta.Dimension
