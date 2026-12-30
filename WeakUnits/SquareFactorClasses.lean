module
public import WeakUnits.OrderSyntax

@[expose] public section

/-! # Positive square-exchange classes and their cuts -/
namespace WeakUnits.Rewriting.Syntax
open Words Orders
variable {P : Rules} {Z : Three P}

/-- A factor is the class of a nonempty string under square exchanges.
The cuts count the actions preceding each internal division. -/
def orbit (l : List (Action Z)) := Locked ExchangePair [] l

inductive SplitAt : List (Action Z) → List Nat → List (List (Action Z) → Prop) → Prop
  | one {l : List (Action Z)} (h : l ≠ []) : SplitAt l [] [orbit l]
  | more {l k : List (Action Z)} {K p} (h : l ≠ []) (t : SplitAt k K p) :
      SplitAt (l ++ k) (l.length :: K.map (l.length + ·)) (orbit l :: p)

def decomposes (l : List (Action Z)) (p : List (List (Action Z) → Prop)) :=
  ∃ k K, orbit l k ∧ SplitAt k K p

def refines (l : List (Action Z)) (p q : List (List (Action Z) → Prop)) :=
  ∃ k K L, orbit l k ∧ SplitAt k K p ∧ SplitAt k L q ∧ K.Sublist L

def flags {n : Nat} (R : Fin n → Fin n → Prop) (D : List (Fin n → Bool)) :=
  D.Pairwise (fun p q => (∀ i, p i = true → q i = true) ∧ p ≠ q) ∧
    ∀ p ∈ D, (∀ i j, R i j → p j = true → p i = true) ∧ (∃ i, p i = true) ∧ ∃ j, p j = false

def reads {n : Nat} (H : List (Fin n) → List (Action Z) → Prop)
    (p : List (List (Action Z) → Prop)) (D : List (Fin n → Bool)) :=
  ∃ w k K, H w k ∧ SplitAt k K p ∧ prefixes w K = D

end WeakUnits.Rewriting.Syntax
