module
public import WeakUnits.PureSupportSystem
public import WeakUnits.GlobeHeight

@[expose] public section

/-! # Every binary shape in all possible directions -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}

namespace Binary

theorem tall (n : Nat) (x : (theta n).Obj) : Tall n x ↔ maximal n x n := by
  induction n with
  | zero => exact iff_of_true trivial rfl
  | succ n ih =>
    constructor
    · rintro ⟨i,t⟩
      exact .inr ⟨i,n,(ih _).mp t,rfl⟩
    rintro (⟨_,l⟩|⟨i,d,t,p⟩)
    · cases l
    obtain rfl : d = n := (Nat.succ.inj p).symm
    exact ⟨i,(ih _).mpr t⟩

theorem slots {x : Shape (theta n)} (p : Pure (n+1) x) (t : Tall (n+1) x) (i : Fin x.len) :
    Pure n (x.slot i) ∧ Tall n (x.slot i) := by
  obtain ⟨d,p⟩ := p
  obtain rfl : d = n+1 := (p _ ((tall _ _).mp t)).symm
  have k (e) (m : maximal n (x.slot i) e) : e = n :=
    Nat.succ.inj (p _ (.inr ⟨i,e,m,rfl⟩))
  obtain ⟨e,u⟩ := has_max n (x.slot i)
  exact ⟨⟨n,k⟩,(tall _ _).mpr ((k e u) ▸ u)⟩

/-- Two top globes glued at the indicated level, counting from zero. -/
def shape : (n : Nat) → Fin n → (theta n).Obj
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases (block 2 (topGlobe n).obj)
      (fun j => block 1 (shape n j)) i

theorem at_zero (n) : shape (n+1) 0 = block 2 (topGlobe n).obj := rfl
theorem at_succ (i : Fin n) : shape (n+1) i.succ = block 1 (shape n i) := rfl

theorem isPure (n) (i : Fin n) : Pure n (shape n i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (pure_block (pure_globe _ _ (topGlobe n).globe) 2) ?_ i
    exact fun j => pure_block (ih j) 1

theorem isTall (n) (i : Fin n) : Tall n (shape n i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ⟨(0 : Fin 2),top_tall n⟩ ?_ i
    exact fun j => ⟨(0 : Fin 1),ih j⟩

theorem not_globe (n) (i : Fin n) : ¬ (Support.thetaSystem n).globe (shape n i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (fun h => (by decide : ¬ 2 ≤ 1) h.1) ?_ i
    exact fun j h => ih j (h.2 (0 : Fin 1))

end Binary
end
end WeakUnits.Theta.Positive.PureSite
