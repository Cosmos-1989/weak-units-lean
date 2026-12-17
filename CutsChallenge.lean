module
public import Std

@[expose] public section

/-!
# Active refinement of an ordered partition

A slot is represented by its event support. Restrict the old cuts to
a smaller support and forget improper or repeated cuts. The criterion
also covers empty slots and constant ordinal maps.
-/
namespace WeakUnits.Pasting
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj

namespace Arrow
variable {m n k : Nat}
def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)
def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
def last (f : Arrow m n) := f.atV m (Nat.le_refl _)
end Arrow
end WeakUnits.Pasting

namespace WeakUnits.Theta.Support.Ordinal
open WeakUnits.Pasting
def Active {m n} (f : Arrow m n) : Prop := f.first = 0 ∧ f.last = n
end WeakUnits.Theta.Support.Ordinal

namespace WeakUnits.Orders
universe u
variable {E : Type u}
def Included (p q : E → Bool) : Prop := ∀ x, p x = true → q x = true
end WeakUnits.Orders

namespace WeakUnits.Join
open WeakUnits.Orders
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop}

def Across (P : E → Prop) (p : E → Bool) :=
  (∃ x, P x ∧ p x = true) ∧ (∃ x, P x ∧ p x = false)

structure Levels (R : E → E → Prop) (P : E → Prop) where
  has : (E → Bool) → Prop
  across : ∀ {p}, has p → Across P p
  support : ∀ {p}, has p → ∀ x, p x = true → P x
  ideal : ∀ {p}, has p → ∀ x y, P x → R x y → p y = true → p x = true
  chain : ∀ {p q}, has p → has q → Included p q ∨ Included q p

namespace Levels
noncomputable def mask (Q : E → Prop) (p : E → Bool) (x : E) : Bool := by
  classical
  exact if Q x then p x else false

theorem mark {p : E → Bool} {x : E} : mask Q p x = true ↔ Q x ∧ p x = true := by
  classical
  by_cases e : Q x <;> simp [mask,e]

noncomputable def crop (h : ∀ x, Q x → P x) (f : Levels R P) : Levels R Q where
  has q := Across Q q ∧ ∃ p, f.has p ∧ mask Q p = q
  across a := a.1
  support := by
    rintro _ ⟨_,p,_,rfl⟩ x t
    exact (mark.mp t).1
  ideal := by
    rintro _ ⟨_,p,a,rfl⟩ x y u v w
    exact mark.mpr ⟨u,f.ideal a x y (h x u) v (mark.mp w).2⟩
  chain := by
    rintro _ _ ⟨_,p,a,rfl⟩ ⟨_,q,b,rfl⟩
    exact (f.chain a b).imp
      (fun k x e => mark.mpr ((mark.mp e).imp_right (k x)))
      (fun k x e => mark.mpr ((mark.mp e).imp_right (k x)))
end Levels
end WeakUnits.Join

namespace WeakUnits.Cutting
open Join Orders
variable {E : Type} {R : E → E → Prop} {P : E → Prop}
noncomputable def total (P : E → Prop) (x : E) : Bool := by
  classical
  exact decide (P x)

def zero (_ : E) := false

structure Scale (F : Levels R P) (n : Nat) where
  cut : ∀ i, i ≤ n → E → Bool
  first : cut 0 (Nat.zero_le _) = zero
  last : cut n (Nat.le_refl _) = total P
  order : ∀ i j hi hj, Included (cut i hi) (cut j hj) ↔ i ≤ j
  inner : ∀ p, F.has p ↔ ∃ i, ∃ h : i < n, 0 < i ∧ cut i (Nat.le_of_lt h) = p
end WeakUnits.Cutting

namespace WeakUnits.Cutting.Scale
open Join Join.Levels Orders Pasting Theta.Support
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop}
  {F : Levels R P} {G : Levels R Q} {H : Levels R S} {m n k : Nat}

def Tracks (A : Scale F m) (B : Scale G n) (f : Arrow m n) :=
  ∀ i hi, B.cut _ (f.bound i hi) = mask Q (A.cut i hi)

variable {A : Scale F m} {B : Scale G n} {C : Scale H k}
    {f g : Arrow m n} {d : Arrow n k}

theorem Tracks.comp (incl : ∀ x, S x → Q x) (h : Tracks A B f) (t : Tracks B C d) :
    Tracks A C (f.comp d) := by sorry

theorem ordinal (A : Scale F m) (B : Scale G n) (incl : ∀ x, Q x → P x) :
    (∀ p, (crop incl F).has p → G.has p) ↔
      ∃ f, Ordinal.Active f ∧ Tracks A B f ∧ ∀ g, Tracks A B g → g = f := by sorry

end WeakUnits.Cutting.Scale
