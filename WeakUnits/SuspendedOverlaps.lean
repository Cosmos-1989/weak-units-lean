module
public import WeakUnits.PositiveHoms

@[expose] public section

/-! # Intersections of simultaneous probes in a positive suspension -/
namespace WeakUnits.Theta.Positive.GlobeTest
open Site Strings Collapse.Wreath
open Pasting (Simp Map Arrow PartialMap Sub KanFibration KanObject HEquiv)
open Pasting.Families (pi)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q : Space W}
    {x y z : C.Obj} {n m : Nat} {K : Simp} {U V : Sub K}

variable {E F : Space W.step} {R : Shape C}

variable {a b : Obj E}

theorem small {p : Hom R (susp x)} (k : Increasing p.outer) :
    R = pt C ∨ ∃ y, R = susp y := by
  rcases Nat.eq_zero_or_pos R.len with z|z
  · exact .inl (Probes.Spine.empty z)
  have l : R.len = 1 := by
    apply Nat.le_antisymm _ z
    apply Nat.le_of_not_gt
    intro h
    have u := k 0 1 (Nat.zero_le _) z (by decide)
    have v := k 1 2 z h (by decide)
    have b : p.outer.atV 2 h ≤ 1 := p.outer.bound 2 h
    omega
  right
  rcases R with ⟨r,t⟩
  change r = 1 at l
  subst r
  exact ⟨t 0,congrArg (Shape.mk 1) (funext fun i => congrArg t (Subsingleton.elim i 0))⟩

theorem horizontal {p : Hom (susp x) (susp y)} (k : W.step.has p) :
    ∃ f : C.hom x y, W.has f ∧ p = up f := by
  have h : p.outer = Arrow.ident 1 := by
    have b : p.outer.atV 1 (Nat.le_refl _) ≤ 1 := p.outer.bound 1 _
    have v := k.1 0 1 (Nat.zero_le _) (Nat.le_refl _) (by decide)
    refine Arrow.ext ?_
    intro i l
    change i ≤ 1 at l
    have r : i = 0 ∨ i = 1 := by omega
    rcases r with rfl|rfl
    · exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le v b))
    exact Nat.le_antisymm b (Nat.lt_of_le_of_lt (Nat.zero_le _) v)
  have e : Cross p.outer (0 : Fin 1) (0 : Fin 1) := by rw [h]; exact self _
  refine ⟨p.inner _ _ e,k.2 _ _ e,Hom.ext h ?_⟩
  intro i j _ _
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem faithful {f g : C.hom x y} (e : up f = up g) : f = g := by
  have h {u v : Hom (susp x) (susp y)} (w : u = v)
      (p : Cross u.outer (0 : Fin 1) (0 : Fin 1)) (q : Cross v.outer (0 : Fin 1) (0 : Fin 1)) :
      u.inner _ _ p = v.inner _ _ q := by subst v; rfl
  exact h e (self _) (self _)

theorem agree_up (s : Bool → C.hom x y) (u : Bool → ((space E a b).obj x).obj n)
    (g : Agrees (space E a b) s u) :
    Agrees E (fun i => up (s i)) (fun i => (u i).val) := by
  intro R i j r t l k e
  rcases small l.1 with h|⟨z,h⟩
  · subst R
    have q : r = t := point_one (congrArg (fun v : Hom (pt C) (susp y) => v.outer.first) e)
    subst t
    have z : r.outer.first ≤ 1 := r.outer.bound 0 _
    rcases Nat.eq_zero_or_pos r.outer.first with h|h
    · obtain rfl : r = source x := point_one h
      exact (u i).property.1.trans (u j).property.1.symm
    obtain rfl : r = target x := point_one (Nat.le_antisymm z h)
    exact (u i).property.2.trans (u j).property.2.symm
  subst R
  obtain ⟨r,lr,rfl⟩ := horizontal l
  obtain ⟨t,kt,rfl⟩ := horizontal k
  exact congrArg Subtype.val (g i j r t lr kt
    (faithful ((up_mul r (s i)).symm.trans (e.trans (up_mul t (s j))))))

end
end WeakUnits.Theta.Positive.GlobeTest
