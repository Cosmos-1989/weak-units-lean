module
public import Std

@[expose] public section

/-! # Ordered partitions of slot events in Lemma 4.1

Time is indexed by the nonempty blocks of an ordered partition. The
order on events is respected, with ties allowed. A subdivision map
preserves both ends and records how many finer blocks are completed at
each cut. Empty slots are allowed.
-/

namespace WeakUnits.Pasting
/-- An order-preserving map of finite nonempty ordinals [m] → [n]. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj

namespace Arrow
variable {m n k : Nat}
/-- The composite of two ordinal maps. -/
def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)
/-- Image of the initial vertex. -/
def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
/-- The image of the final vertex. -/
def last (f : Arrow m n) := f.atV m (Nat.le_refl _)
end Arrow
end WeakUnits.Pasting

namespace WeakUnits.Theta.Support.Ordinal
open WeakUnits.Pasting
/-- An active ordinal map preserves both endpoints. -/
def Active {m n} (f : Arrow m n) : Prop := f.first = 0 ∧ f.last = n
end WeakUnits.Theta.Support.Ordinal

namespace WeakUnits.Orders
universe u
variable {E : Type u}
/-- Inclusion of subsets represented by Boolean functions. -/
def Included (p q : E → Bool) : Prop := ∀ x, p x = true → q x = true
end WeakUnits.Orders

namespace WeakUnits.Join
open WeakUnits.Orders
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop}

/-- The cut has members and nonmembers in the indicated subset. -/
def Across (P : E → Prop) (p : E → Bool) :=
  (∃ x, P x ∧ p x = true) ∧ (∃ x, P x ∧ p x = false)

/-- A nested collection of nonempty proper ideals supported on P. -/
structure Levels (R : E → E → Prop) (P : E → Prop) where
  has : (E → Bool) → Prop
  across : ∀ {p}, has p → Across P p
  support : ∀ {p}, has p → ∀ x, p x = true → P x
  ideal : ∀ {p}, has p → ∀ x y, P x → R x y → p y = true → p x = true
  chain : ∀ {p q}, has p → has q → Included p q ∨ Included q p

/-- Some finite list contains every element. -/
def Listed (X : Type) := ∃ s : List X, ∀ x, x ∈ s
end WeakUnits.Join

namespace WeakUnits.Cutting
open Join
variable {E : Type} {R : E → E → Prop} {P Q : E → Prop}

/-- A presentation by blocks assigns each event to its unique block.
Surjectivity excludes empty blocks. The comparison is weak, so two
comparable events may still occur in the same factor. -/
structure Ranked (R : E → E → Prop) (P : E → Prop) where
  size : Nat
  block : Subtype P → Fin size
  onto : Function.Surjective block
  ordered : ∀ x y, R x.val y.val → (block x).val ≤ (block y).val

namespace Ranked
open Pasting (Arrow)
variable (A : Ranked R P) (B' : Ranked R Q) (j : ∀ x, Q x → P x)

/-- The inclusion of the chosen events into the larger set. -/
def includeEvent (x : Subtype Q) : Subtype P := ⟨x.val,j x.val x.property⟩

/-- The ordinal map counts blocks so that prefix membership agrees on all retained events. -/
def Counts (u : Arrow A.size B'.size) : Prop :=
  ∀ i hi (x : Subtype Q), (B'.block x).val < u.atV i hi ↔
    (A.block (includeEvent j x)).val < i

end Ranked

/-- The chain consists exactly of the interior prefix cuts of the ranked partition. -/
def RecordsCuts (A : Ranked R P) (F : Levels R P) : Prop :=
  ∀ p, F.has p ↔ ∃ i, 0 < i ∧ i < A.size ∧
    ∀ x, p x = true ↔ ∃ h : P x, (A.block ⟨x,h⟩).val < i

/-- A monotone surjection merges consecutive blocks of B to give A. -/
def Collapses (A B : Ranked R P) : Prop :=
  ∃ q : Fin B.size → Fin A.size, Function.Surjective q ∧
    (∀ i j, i ≤ j → q i ≤ q j) ∧ ∀ x, q (B.block x) = A.block x

/-- Ranked partitions correspond to chains of proper ideals, and merging blocks corresponds to inclusion of chains. -/
theorem ordered_partitions (h : Listed E) (R : E → E → Prop) (P : E → Prop) :
    (∀ A : Ranked R P, ∃ F, RecordsCuts A F ∧ ∀ G, RecordsCuts A G → G = F) ∧
    (∀ F : Levels R P, ∃ A, RecordsCuts A F ∧ ∀ B, RecordsCuts B F → B = A) ∧
    (∀ (A B : Ranked R P) (F G : Levels R P), RecordsCuts A F → RecordsCuts B G →
      ((∀ p, F.has p → G.has p) ↔ Collapses A B)) := by sorry

/-- Restriction drops empty blocks and characterizes refinements by the unique active map recording the cuts. -/
theorem drop_empty (h : Listed E) (A : Ranked R P) (j : ∀ x, Q x → P x) :
    ∃ B : Ranked R Q, (∃ s : Fin B.size → Fin A.size,
      (∀ u v, s u < s v ↔ u < v) ∧
      (∀ y, s (B.block y) = A.block (Ranked.includeEvent j y)) ∧
      (∀ i, (∃ k, s k = i) ↔ ∃ x : Subtype P, Q x.val ∧ A.block x = i)) ∧
    ∀ D : Ranked R Q, Collapses B D ↔
      ∃ u, Theta.Support.Ordinal.Active u ∧ A.Counts D j u ∧ ∀ v, A.Counts D j v → v = u := by sorry

end WeakUnits.Cutting
