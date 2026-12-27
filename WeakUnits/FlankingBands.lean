module
public import WeakUnits.StripInlets

@[expose] public section

/-! # A central band flanked by two optional bands -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


abbrev Flank (G : U.Ends → Type) := Option (Tile G)

structure Triple (G : U.Ends → Type) where
  left : Flank G
  mid : Tile G
  right : Flank G

namespace Triple
variable {G K : U.Ends → Type} {D : Widths U}
    {x y z u v w a b c d e g : Tile G} {l r t L R P : Flank G} {i j n m : Nat}

def inputs (l : Flank G) := l.map Piece.src
def outputs (l : Flank G) := l.map Piece.tgt

def width (D : Widths U) : Option (Piece U) → Nat
  | none => 0
  | some x => D.len x

inductive OnLeft : Flank G → Tile G → Tile G → Prop where
  | nil (x : Tile G) : OnLeft none x x
  | add {a b c : Tile G} : H a b c → OnLeft (some a) b c

inductive OnRight : Tile G → Flank G → Tile G → Prop where
  | nil (x : Tile G) : OnRight x none x
  | add {a b c : Tile G} : H a b c → OnRight a (some b) c

inductive Down : Flank G → Flank G → Flank G → Prop where
  | nil : Down none none none
  | add {a b c : Tile G} : Vt a b c → Down (some a) (some b) (some c)

theorem OnLeft.unique (p : OnLeft l x y) (q : OnLeft l x z) : y = z := by
  cases p with
  | nil => cases q; rfl
  | add p => cases q with | add q => exact p.unique q

theorem OnRight.unique (p : OnRight x l y) (q : OnRight x l z) : y = z := by
  cases p with
  | nil => cases q; rfl
  | add p => cases q with | add q => exact p.unique q

theorem Down.unique (p : Down l r t) (q : Down l r P) : t = P := by
  cases p with
  | nil => cases q; rfl
  | add p => cases q with | add q => exact congrArg some (p.unique q)

theorem Down.ends (p : Down l r t) :
    inputs t = inputs l ∧ outputs l = inputs r ∧ outputs t = outputs r := by
  cases p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | add p =>
    exact ⟨congrArg some p.vertical.1,congrArg some p.vertical.2.1,congrArg some p.vertical.2.2⟩

theorem OnLeft.in_size (D : Widths U) (p : OnLeft l x y) :
    D.len y.src = width D (inputs l) + D.len x.src := by
  cases p with
  | nil => exact (Nat.zero_add _).symm
  | add p => exact D.add p.horizontal.1

theorem OnLeft.out_size (D : Widths U) (p : OnLeft l x y) :
    D.len y.tgt = width D (outputs l) + D.len x.tgt := by
  cases p with
  | nil => exact (Nat.zero_add _).symm
  | add p => exact D.add p.horizontal.2

theorem OnRight.in_size (D : Widths U) (p : OnRight x l y) :
    D.len y.src = D.len x.src + width D (inputs l) := by
  cases p with
  | nil => rfl
  | add p => exact D.add p.horizontal.1

theorem OnRight.out_size (D : Widths U) (p : OnRight x l y) :
    D.len y.tgt = D.len x.tgt + width D (outputs l) := by
  cases p with
  | nil => rfl
  | add p => exact D.add p.horizontal.2

def Total (A : Triple G) (x : Tile G) := ∃ y, OnLeft A.left A.mid y ∧ OnRight y A.right x

variable {A B C : Triple G}

theorem Total.unique (p : A.Total x) (q : A.Total y) : x = y := by
  obtain ⟨u,h,k⟩ := p
  obtain ⟨v,f,g⟩ := q
  cases h.unique f
  exact k.unique g

theorem Total.single (x : Tile G) : Total ⟨none,x,none⟩ x := ⟨x,.nil _,.nil _⟩

theorem Total.in_size (D : Widths U) (p : A.Total x) :
    D.len x.src = width D (inputs A.left) + D.len A.mid.src + width D (inputs A.right) := by
  obtain ⟨_,h,k⟩ := p
  rw [k.in_size D,h.in_size D]

theorem Total.out_size (D : Widths U) (p : A.Total x) :
    D.len x.tgt = width D (outputs A.left) + D.len A.mid.tgt + width D (outputs A.right) := by
  obtain ⟨_,h,k⟩ := p
  rw [k.out_size D,h.out_size D]

end Triple

end
end WeakUnits.Cells.Plane
