module
public import WeakUnits.VertexImages

@[expose] public section

/-! # Connectedness of the slots and vertices meeting a fixed ordinal level -/
namespace WeakUnits.Theta
open Site
namespace Expansion
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

open Collapse.Wreath Strings
open Pasting (Arrow)
open Support (wreathSystem)
variable {X Y Z : Shape C} {m n : Nat}


variable {D : Type} {f : Arrow m n} {i : Nat}

structure AtLevel (f : Arrow m n) (i : Nat) (D : Type) where
  point : ∀ j h, f.atV j h = i → D
  slot : ∀ j, Span f j i → D
  start : ∀ (j : Fin m) h e, point j.val (Nat.le_of_lt j.isLt) e = slot j h
  stop : ∀ (j : Fin m) h e, point (j.val+1) j.isLt e = slot j h

namespace AtLevel
variable (a : AtLevel f i D)

theorem neighbours {j k : Nat} (hj hk e g) (h : j ≤ k) :
    a.point j hj e = a.point k hk g := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; rfl
  | succ k ih =>
    by_cases t : j = k+1
    · subst j; rfl
    have l : j ≤ k := by omega
    have b : k ≤ m := Nat.le_of_succ_le hk
    have r : f.atV k b = i := Nat.le_antisymm
      (Nat.le_trans (f.mono _ _ _ _ (Nat.le_succ k)) (Nat.le_of_eq g))
      (Nat.le_trans (Nat.le_of_eq e.symm) (f.mono _ _ _ _ l))
    have u : Span f ⟨k,hk⟩ i := ⟨Nat.le_of_eq r,Nat.le_of_eq g.symm⟩
    exact (ih b r l).trans ((a.start _ u r).trans (a.stop _ u g).symm)

theorem points {j k : Nat} (hj hk e g) :
    a.point j hj e = a.point k hk g := by
  rcases Nat.le_total j k with h|h
  · exact a.neighbours _ _ _ _ h
  exact (a.neighbours _ _ _ _ h).symm

theorem same (h : Support.Ordinal.Active f) (hi : i ≤ n) :
    ∃ d, (∀ j hj e, a.point j hj e = d) ∧ ∀ j e, a.slot j e = d := by
  by_cases g : ∃ j, ∃ hj, f.atV j hj = i
  · obtain ⟨k,hk,w⟩ := g
    refine ⟨a.point k hk w,fun _ _ _ => a.points _ _ _ _,?_⟩
    intro j s
    rcases Nat.le_total k j.val with l|l
    · have e := Nat.le_antisymm s.1 (Nat.le_trans (Nat.le_of_eq w.symm) (f.mono _ _ _ _ l))
      exact (a.start _ s e).symm.trans (a.points _ _ _ _)
    by_cases d : k = j.val
    · subst k
      exact (a.start _ s w).symm
    have e := Nat.le_antisymm (Nat.le_trans (f.mono _ k _ hk (show j.val+1 ≤ k by omega))
      (Nat.le_of_eq w)) s.2
    exact (a.stop _ s e).symm.trans (a.points _ _ _ _)
  have hi' := Nat.lt_of_le_of_ne hi (fun e => g ⟨m,Nat.le_refl _,h.2.trans e.symm⟩)
  obtain ⟨k,w⟩ := Support.Ordinal.onto h ⟨i,hi'⟩
  refine ⟨a.slot k ⟨w.1,Nat.le_of_lt w.2⟩,fun j hj e => False.elim (g ⟨j,hj,e⟩),?_⟩
  intro j s
  have v : Cross f j ⟨i,hi'⟩ := ⟨s.1,Nat.lt_of_le_of_ne s.2 (fun e => g ⟨_,_,e.symm⟩)⟩
  cases same_slot w v
  rfl

end AtLevel
end Expansion
end WeakUnits.Theta
