module
public import WeakUnits.RectangularIndex

@[expose] public section

/-! # Purity by maximal generators and the rectangular description of globes -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

namespace Rect
variable {D : Cat} {V : Wide D} {W : Wide C}

/-- A leaf of a wreath tree gives a maximal generator. Vertices are maximal
only at a node with no columns. -/
noncomputable def maximal : (n : Nat) → (theta n).Obj → Nat → Prop
  | 0, _, d => d = 0
  | n+1, t, d => (Shape.len t = 0 ∧ d = 0) ∨
      ∃ i d', maximal n (Shape.slot t i) d' ∧ d = d'+1

def Pure (n) (t : (theta n).Obj) := ∃ d, ∀ e, maximal n t e → e = d

theorem has_max (n : Nat) (t : (theta n).Obj) : ∃ d, maximal n t d := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    by_cases h : Shape.len t = 0
    · exact ⟨0,.inl ⟨h,rfl⟩⟩
    let i : Fin (Shape.len t) := ⟨0,Nat.pos_of_ne_zero h⟩
    obtain ⟨d,u⟩ := ih (Shape.slot t i)
    exact ⟨_,.inr ⟨i,d,u,rfl⟩⟩

theorem pure_block {t : (theta n).Obj} (h : Pure n t) (m) :
    Pure (n+1) (block m t) := by
  obtain ⟨d,e⟩ := h
  by_cases p : m = 0
  · subst m
    refine ⟨0,?_⟩
    rintro k (⟨_,rfl⟩|⟨i,_⟩)
    · rfl
    exact Fin.elim0 i
  refine ⟨d+1,?_⟩
  rintro k (⟨w,_⟩|⟨i,j,u,rfl⟩)
  · exact (p w).elim
  exact congrArg Nat.succ (e j u)

theorem pure (n) (t : (product n).Obj) : Pure n ((rho n).obj t) := by
  induction n with
  | zero => exact ⟨0,fun _ h => h⟩
  | succ n ih => exact pure_block (ih (Prod.snd t)) (Prod.fst t)

theorem empty_eq (x : C.Obj) : block 0 x = pt C :=
  congrArg (Shape.mk 0) (funext fun i => Fin.elim0 i)

theorem globe (n) (t : (theta n).Obj) (g : (Support.thetaSystem n).globe t) :
    ∃ p, (rho n).obj p = t := by
  induction n with
  | zero => exact ⟨(),Subsingleton.elim (α := Unit) _ _⟩
  | succ n ih =>
    rcases globe_cases (S := Support.thetaSystem n) t g with rfl|⟨x,h,rfl⟩
    · exact ⟨(0,(product n).pt),empty_eq _⟩
    obtain ⟨q,rfl⟩ := ih x h
    exact ⟨(1,q),rfl⟩

theorem pure_globe (n) (t : (theta n).Obj) (g : (Support.thetaSystem n).globe t) : Pure n t := by
  obtain ⟨p,rfl⟩ := globe n t g
  exact pure n p

end Rect
end Positive
end WeakUnits.Theta
