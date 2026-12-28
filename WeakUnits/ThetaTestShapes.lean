module
public import WeakUnits.GlobularTest
public import WeakUnits.DirectComparison

@[expose] public section

/-! # The Segal core test directly on the iterated wreath product -/

namespace WeakUnits.Theta.Direct
open Site Pasting
noncomputable section
variable {C : Cat} {n : Nat}

structure Cells (C : Cat) where
  disk : C.Obj → Prop
  inert : ∀ {x y}, C.hom x y → Prop

def step (s : Cells C) : Cells (wreath C) where
  disk x := x.len ≤ 1 ∧ ∀ i, s.disk (x.slot i)
  inert f := (∀ i h, f.outer.atV i h = f.outer.first + i) ∧
    ∀ i j h, s.inert (f.inner i j h)

def cells : (n : Nat) → Cells (theta n) :=
  Nat.rec (motive := fun n => Cells (theta n)) ⟨fun _ => True,fun _ => True⟩
    (fun _ s => step s)

/-- The union of the images of all inert maps from globes. -/
def Core (z : (theta n).Obj) (A : Part (yo z)) : Prop :=
  ∀ {x} (f : (theta n).hom x z), A.has f ↔
    ∃ y, ∃ a : (theta n).hom x y, ∃ b : (theta n).hom y z,
      (cells n).disk y ∧ (cells n).inert b ∧ (theta n).mul a b = f

def Segal (T : Pre (theta n)) : Prop :=
  InjectiveFor WeakMap T ∧ ∀ z A, Core z A → Exact T A (full _)

theorem cells_eq (n : Nat) :
    cells n = ⟨(Support.thetaSystem n).globe,(Support.thetaSystem n).inert⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (cells n) = _
    rw [ih]
    rfl

theorem segal_iff (T : Pre (theta n)) :
    Segal T ↔ SegalFibrant (Support.thetaSystem n) T := by
  unfold Segal Core
  rw [cells_eq]
  exact GlobularTest.local_iff

end
end WeakUnits.Theta.Direct
