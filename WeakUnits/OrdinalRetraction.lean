module
public import WeakUnits.SimplicialHorn

@[expose] public section

/-! # Simultaneous retractions onto nonempty faces -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Horn
variable {i j : Nat}

private theorem projection (P : Nat → Prop) (n : Nat) (e : ∃ a, a ≤ n ∧ P a) :
    ∃ r : Nat → Nat, (∀ a, r a ≤ n ∧ P (r a)) ∧
      (∀ a, a ≤ n → P a → r a = a) ∧ ∀ a b, a ≤ b → r a ≤ r b := by
  induction n with
  | zero =>
    obtain ⟨a,h,k⟩ := e
    have q : a = 0 := by omega
    subst a
    exact ⟨fun _ => 0,fun _ => ⟨Nat.le_refl _,k⟩,fun _ h _ => (Nat.eq_zero_of_le_zero h).symm,fun _ _ _ => Nat.le_refl _⟩
  | succ n ih =>
    by_cases l : ∃ a, a ≤ n ∧ P a
    · obtain ⟨r,p,h,m⟩ := ih l
      by_cases w : P (n+1)
      · refine ⟨fun a => if a ≤ n then r a else n+1,?_,?_,?_⟩
        · intro a
          dsimp only
          split
          · exact ⟨Nat.le.step (p a).1,(p a).2⟩
          exact ⟨Nat.le_refl _,w⟩
        · intro a b c
          dsimp only
          split
          · exact h a ‹_› c
          omega
        intro a b ab
        have := m a b ab
        have := (p a).1
        dsimp only
        split <;> split <;> omega
      refine ⟨r,fun a => ⟨Nat.le.step (p a).1,(p a).2⟩,?_,m⟩
      intro a b c
      have : a ≠ n+1 := fun s => w (s ▸ c)
      exact h a (by omega) c
    have u : ∀ a, a ≤ n+1 → P a → n+1 = a := by
      intro a h p
      have : ¬ a ≤ n := fun g => l ⟨a,g,p⟩
      omega
    obtain ⟨a,h,p⟩ := e
    have := u a h p
    subst a
    exact ⟨fun _ => n+1,fun _ => ⟨Nat.le_refl _,p⟩,u,fun _ _ _ => Nat.le_refl _⟩

theorem retract_onto (P : Nat → Prop) (e : ∃ a, a ≤ n ∧ P a) :
    ∃ r : Arrow n n, (∀ a h, P (r.atV a h)) ∧ ∀ a h, P a → r.atV a h = a := by
  obtain ⟨r,p,h,m⟩ := projection P n e
  exact ⟨⟨fun i _ => r i,fun i _ => (p i).1,fun i j _ _ => m i j⟩,fun a _ => (p a).2,h⟩

def image (u : Arrow k n) (i : Nat) := ∃ a h, u.atV a h = i

theorem factors (u : Arrow k n) (v : Arrow m n) :
    ∃ r : Arrow n n, (∀ a h, image u (r.atV a h) ∨ image v (r.atV a h)) ∧
      u.comp r = u ∧ v.comp r = v := by
  obtain ⟨r,p,w⟩ := retract_onto (n := n) (fun i => image u i ∨ image v i)
    ⟨_,u.bound 0 (Nat.zero_le _),.inl ⟨0,_,rfl⟩⟩
  exact ⟨r,p,Arrow.ext fun i h => w _ _ (.inl ⟨i,h,rfl⟩),
    Arrow.ext fun i h => w _ _ (.inr ⟨i,h,rfl⟩)⟩

end Horn
end WeakUnits.Pasting
