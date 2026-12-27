module
public import WeakUnits.FeedingPaths

@[expose] public section

/-! # Horizontal neighbours have padding available at every input -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

namespace Shield
open Band

/-- Every input of every operation in this subword has a nonempty sheet. -/
def Plain (R : Amount G) (y : Tile G) := ∀ γ, Present y γ → 0 < R.inlet γ

theorem Plain.down {R : Amount G} (h : Plain R y) (p : Subword z y) : Plain R z :=
  fun _ u => h _ (u.up p)

variable {M : Nat}

namespace Pair
variable (w : Pair D x α β)
include w

theorem output_free (M : Nat) : M ≤ (policy D x α β M).outlet α := by
  change M ≤ output _ _ _ _ _ _
  rw [output,ite_eq_right (fun e => e.elim (no_arm w w.left) w.distinct)]
  split <;> omega

theorem inlet_free (h : 0 < M) (e : γ ≠ α) (l : ¬ Earlier D x γ α)
    (r : ¬ Earlier D x α γ) : 0 < (policy D x α β M).inlet γ := by
  have f : ¬ Arm D x α β γ := fun u =>
    u.elim l (fun k => r (w.order.trans w.simple k))
  change 0 < input _ _ _ _ _ _
  rw [input,ite_eq_right (fun t => t.elim f e)]
  split <;> omega

theorem plain_left (h : 0 < M) (u : Subword c x) (p : H a b c) (q : Present b α) :
    Plain (policy D x α β M) a := by
  intro γ t
  exact w.inlet_free h (fun e => (w.simple.subword u).disjoint p (e ▸ t) q)
    (Earlier.across p u w.simple t q) (Earlier.across_rev p u w.simple t q)

theorem plain_right (h : 0 < M) (u : Subword c x) (p : H a b c) (q : Present a α) :
    Plain (policy D x α β M) b := by
  intro γ t
  exact w.inlet_free h (fun e => (w.simple.subword u).disjoint p q (e ▸ t))
    (Earlier.across_rev p u w.simple q t) (Earlier.across p u w.simple q t)

theorem plain_before (h : 0 < M) (u : Subword c x) (p : Vt a b c) (q : Present b α)
    (r : Subword t a) (e : ∀ γ, Present t γ → ¬ Earlier D c γ α) :
    Plain (policy D x α β M) t := by
  intro γ v
  refine w.inlet_free h (fun f => (w.simple.subword u).disjoint p (f ▸ v.up r) q)
    (fun l => e γ v ?_) (Earlier.later p u w.simple (v.up r) q)
  exact l.restrict u w.simple ((v.up r).up (.left p)) (q.up (.right p))

theorem prior_depth (u : Subword c x) (p : Vt a b c) (q : Feeds D b α j)
    (v : travel D a i j l) : depth D l = 0 := by
  have d : ∀ γ ∈ l, (branches D G).onGen γ.2 = 0 := by
    intro γ h
    exact (no_branch D γ.2).mpr (w.unary_arm (.inl ((q.prior p v h).lift u)))
  clear v
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [depth_cons,d a (List.mem_cons_self ..),ih (fun γ h => d γ (List.mem_cons_of_mem _ h))]

theorem no_branch_before (u : Subword c x) (p : Vt a b c) (q : Feeds D b α j) :
    ¬ toPort D a j := by
  rintro ⟨_,_,e,h⟩
  rw [w.prior_depth u p q e] at h
  omega
end Pair

end Shield

end Paths

end
end WeakUnits.Cells.Plane
