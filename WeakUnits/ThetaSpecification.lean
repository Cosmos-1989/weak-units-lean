module
public import WeakUnits.ThetaTower

@[expose] public section

/-! # Simultaneous specification of the sites and their globe boundaries -/
namespace WeakUnits.Theta
open Collapse

theorem disk_class (n : Nat) (x : (theta n).Obj) :
    (Support.thetaSystem n).globe x ↔ ∃ j, j ≤ n ∧ x = disk n j := by
  constructor
  · induction n with
    | zero => exact fun _ => ⟨0,Nat.le_refl _,rfl⟩
    | succ n ih =>
      change Shape (theta n) at x
      rcases x with ⟨m,v⟩
      intro h
      have t : m ≤ 1 := h.1
      rcases Nat.eq_or_lt_of_le t with rfl|k
      · obtain ⟨j,l,u⟩ := ih (v 0) (h.2 (0 : Fin 1))
        refine ⟨j+1,Nat.succ_le_succ l,?_⟩
        apply congrArg (Shape.mk 1)
        exact funext fun i => (congrArg v (Subsingleton.elim i 0)).trans u
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k)
      refine ⟨0,Nat.zero_le _,?_⟩
      apply congrArg (Shape.mk 0)
      exact funext fun i => Fin.elim0 i
  rintro ⟨j,_,rfl⟩
  exact disk_globe n j

/-- All finite Θ categories, with no factorization or collapse hypotheses. -/
theorem theta_coordinates :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n)) (D : ∀ n, Nat → (C n).Obj)
      (w : ∀ n, Coordinates (S n) (S (n+1))),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, D n 0 = (C n).pt) ∧
      (∀ n j, D (n+1) (j+1) = (w n).form ⟨1,fun _ => D n j⟩) ∧
      (∀ n x, (S n).globe x ↔ ∃ j, j ≤ n ∧ x = D n j) ∧
      (∀ n x, ∃ f : (C n).hom (D n n) x, (S n).active f ∧ ∀ g, (S n).active g → f = g) ∧
      (∀ n, Collapse (C n) (S n) ∧ GlobeSplit (S n)) ∧
      (∀ n j, j < n → Nonempty (GlobeFaces (S n) (D n j) (D n (j+1)))) := by
  refine ⟨theta,Support.thetaSystem,disk,coordinates,fun _ => rfl,fun _ => ⟨trivial,trivial⟩,
    ?_,fun _ _ => rfl,disk_class,?_,fun n => ⟨thetaClosed _,thetaGlobeSplit _⟩,disk_faces⟩
  · intro n
    cases n <;> rfl
  intro n x
  rw [disk_top n]
  exact ⟨_,(topGlobe n).active x,fun _ g => thetaGlobeActiveEq _ (topGlobe n).globe
    ((topGlobe n).active x) g⟩

end WeakUnits.Theta
