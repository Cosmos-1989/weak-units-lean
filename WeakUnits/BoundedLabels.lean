module
public import WeakUnits.RecordedFibration

@[expose] public section

/-! # A small supply of labels closed under records of all simplicial operators -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}

/-- A new label may retain one value and one further value for every
operator into the given simplex. -/
structure Room (V : Type) where
  blank : V
  store : ∀ n, V → (∀ m, Arrow m n → V) → V
  separate : ∀ {n a b f g}, store n a f = store n b g → a = b ∧ f = g

abbrev Index := Σ m : Nat, Σ n : Nat, Arrow m n
abbrev Supply (X : Simp) := List Index → Option (Σ n, X.obj n)

def record (n : Nat) (x : Supply X) (f : ∀ m, Arrow m n → Supply X) : Supply X
  | [] => x []
  | ⟨m,k,u⟩ :: l => if h : k = n then f m (h ▸ u) l else x l

def room (X : Simp) : Room (Supply X) where
  blank _ := none
  store := record
  separate := by
    intro n a b f g h
    constructor
    · funext l
      have t := congrFun h (⟨n+1,n+1,Arrow.ident _⟩ :: l)
      simpa only [record,Nat.succ_ne_self,dite_eq_right,not_false_eq_true] using t
    funext m u l
    have t := congrFun h (⟨m,n,u⟩ :: l)
    simpa only [record,dite_eq_left] using t

def simple (X : Simp) : Tags X (Supply X) := fun {n} x _ => some ⟨n,x⟩

theorem simple_separates (p : Map X Y) : Separates p (simple X) := by
  intro n x y _ h
  have w : (⟨n,x⟩ : Σ n, X.obj n) = ⟨n,y⟩ := Option.some.inj (congrFun h [])
  exact eq_of_heq (Sigma.mk.inj w).2

def Sized (V : Type) (p : Map X Y) := ∃ t : Tags X V, Separates p t

end
end WeakUnits.Pasting.Horn.Classifier
