module
public import WeakUnits.RunUniqueness

@[expose] public section

/-! # The only breaks in a string are original endpoints and changes of inner code -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

namespace Runs
variable {l : Nat} {f : Arrow m n} {r : Arrow k n} {u : Arrow m k}

variable {A : Fin m → Type}

/-- A separate alphabet belongs to each source column. -/
abbrev Profile (f : Arrow m n) (A : Fin m → Type) := ∀ i j, Cross f i j → A i

def Mark (p : Profile f A) (a : Nat) := Occurs f a ∨
  ∃ i j k, ∃ h : Cross f i j, ∃ t : Cross f i k,
    j.val+1 = k.val ∧ k.val = a ∧ p i j h ≠ p i k t

theorem inside (p : Profile f A) (a) (h : Mark p a) : f.first ≤ a ∧ a ≤ f.last := by
  rcases h with e|⟨i,j,k,_,t,_,rfl,_⟩
  · exact bounds e
  exact ⟨Nat.le_trans (f.low _ _) t.1,Nat.le_trans (Nat.le_of_lt t.2) (f.high _ _)⟩

theorem division (p : Profile f A) :
    ∃ k, ∃ u : Arrow m k, ∃ r : Arrow k n, Support.Ordinal.Active u ∧
      Increasing r ∧ u.comp r = f ∧ ∀ a, Occurs r a ↔ Mark p a := by
  have ne : ∃ a, Mark p a := ⟨_,.inl (occurs f 0 (Nat.zero_le _))⟩
  obtain ⟨k,r,b,q⟩ := enumerate n (Mark p) ne
    (fun i h => Nat.le_trans (inside p i h).2 f.last_le)
  obtain ⟨u,e⟩ := along b (f := f) (fun i h => (q i).mpr (.inl h))
  refine ⟨k,u,r,active b ?_,b,e,q⟩
  rw [e]
  exact fun i h => inside p i ((q i).mp h)

variable (p : Profile (u.comp r) A) (q : ∀ a, Occurs r a ↔ Mark p a)

include q in
theorem same {i j} (b : Cross u i j) {v w}
    (x : Cross r j v) (y : Cross r j w) (e : v.val ≤ w.val) :
    p i v (compose_cross b x) = p i w (compose_cross b y) := by
  obtain ⟨w,hw⟩ := w
  change v.val ≤ w at e
  induction e with
  | refl => rfl
  | @step w t ih =>
    let z : Fin n := ⟨w,Nat.lt_of_succ_lt hw⟩
    have a : Cross r j z := ⟨Nat.le_trans x.1 t,Nat.lt_of_succ_lt y.2⟩
    refine (ih z.isLt a).trans ?_
    apply Classical.byContradiction
    intro h
    have g := (q (w+1)).mpr (.inr ⟨i,z,⟨w+1,hw⟩,compose_cross b a,compose_cross b y,rfl,rfl,h⟩)
    exact skips r j (Nat.lt_succ_of_le a.1) y.2 g

include q in
theorem constant {i j} (b : Cross u i j) {v w}
    (x : Cross r j v) (y : Cross r j w) :
    p i v (compose_cross b x) = p i w (compose_cross b y) := by
  rcases Nat.le_total v.val w.val with e|e
  · exact same p q b x y e
  exact (same p q b y x e).symm

end Runs
end Positive
end WeakUnits.Theta
