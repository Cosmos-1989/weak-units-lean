module
public import Std
@[expose] public section
/-! # Reading horizontal cuts from the wire graph
A wire acquires an address at its birth. Adjacent input wires are in
different components precisely at a seam, with unique factor labels. -/

namespace WeakUnits.Obstruction

universe u

variable {V : Type} {E : V → V → Sort u} {x y z : V}

/-- A finite route through directed edges, traversed in either direction. -/
inductive Route (E : V → V → Sort u) (x : V) : V → Type u where
  | start : Route E x x
  | next {y z : V} : Route E x y → E y z → Route E x z
  | prev {y z : V} : Route E x y → E z y → Route E x z
end WeakUnits.Obstruction

namespace WeakUnits.Fibres
universe u v
variable {B : Type u} {X : B → Type v} {directions : Nat} {P : Fin directions → B → B → B → Prop}
/-- An operation at every allowed boundary, with no values required on unmatched inputs. -/
abbrev Ops (Y : B → Type v) (P : Fin directions → B → B → B → Prop) :=
  ∀ {i a b c}, P i a b c → Y a → Y b → Y c

/-- Associativity and interchange on every typed triple and rectangle, in execution order. -/
def Strict {Y : B → Type v} (m : Ops Y P) : Prop :=
  (∀ {i a b c d e f} (ab : P i a b d) (dc : P i d c f)
    (bc : P i b c e) (ae : P i a e f) (x : Y a) (y : Y b) (z : Y c),
    m dc (m ab x y) z = m ae x (m bc y z)) ∧
  (∀ {i j a b c d e f g h k}, i < j →
    ∀ (ab : P j a b e) (cd : P j c d f) (ef : P i e f k)
      (ac : P i a c g) (bd : P i b d h) (gh : P j g h k)
      (x : Y a) (y : Y b) (z : Y c) (w : Y d),
      m ef (m ab x y) (m cd z w) = m gh (m ac x z) (m bd y w))
end WeakUnits.Fibres

namespace WeakUnits.Cells
open WeakUnits.Fibres
universe u
/-- Partial operations on the boundaries. -/
structure Signature (B : Type u) (d : Nat) (directions : Nat := 4) where
  P : Fin directions → B → B → B → Prop
  below : ∀ {i a b c}, P i a b c → i.val < d
  unique : ∀ {i a b c f}, P i a b c → P i a b f → c = f
  triple : ∀ {i a b c e f}, P i a b e → P i b c f →
    ∃ g, P i e c g ∧ P i a f g
  rect : ∀ {i j a b c d e f g h}, i < j → P j a b e → P j c d f →
    P i a c g → P i b d h → ∃ k, P i e f k ∧ P j g h k

variable {B : Type u} {d directions : Nat} {S : Signature B d directions}

/-- Cells over each boundary with strictly associative, interchanging products. -/ structure Layer (S : Signature B d directions) where
  X : B → Type u
  op : Ops X S.P
  laws : Strict (P := S.P) (Y := X) op

/-- The boundary signature of objects, with no compositions. -/ def initial (directions : Nat := 4) : Signature PUnit.{u+1} 0 directions where
  P _ _ _ _ := False
  below h := False.elim h
  unique h := False.elim h
  triple h := False.elim h
  rect _ h := False.elim h

/-- A set viewed as a layer of objects. -/ def objects (O : Type u) (directions : Nat := 4) : Layer (initial directions) where
  X _ := O
  op h := False.elim h
  laws := ⟨fun h => False.elim h,fun _ h => False.elim h⟩

namespace Layer
variable (A : Layer S)

/-- A pair of parallel cells, the boundary of a cell one dimension higher. -/ structure Ends where
  wall : B
  src : A.X wall
  tgt : A.X wall

/-- Multiply boundaries componentwise in a lower direction or concatenate across a common middle face. -/ inductive Join : Fin directions → A.Ends → A.Ends → A.Ends → Prop
  | low {i a b c} (p : S.P i a b c) (x x' : A.X a) (y y' : A.X b) :
    Join i ⟨a,x,x'⟩ ⟨b,y,y'⟩ ⟨c,A.op p x y,A.op p x' y'⟩
  | top {i : Fin directions} (hi : i.val = d) {a} (x y z : A.X a) :
    Join i ⟨a,x,y⟩ ⟨a,y,z⟩ ⟨a,x,z⟩

/-- Every admissible direction lies below the next dimension. -/ theorem bound {i a b c} (p : A.Join i a b c) : i.val < d+1 := by
  cases p with
  | low p => exact Nat.lt_succ_of_lt (S.below p)
  | top h => exact Nat.lt_succ_of_le (Nat.le_of_eq h)

/-- Two composable boundaries have a unique composite boundary. -/ theorem unique {i a b c f} (p : A.Join i a b c) (q : A.Join i a b f) : c = f := by
  cases p with
  | low p =>
    cases q with
    | low q => cases S.unique p q; rfl
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
  | top h =>
    cases q with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top => rfl

/-- A composable triple of boundaries admits both bracketings with the same result. -/
theorem triple {i a b c e f} (ab : A.Join i a b e) (bc : A.Join i b c f) :
    ∃ g, A.Join i e c g ∧ A.Join i a f g := by
  cases ab with
  | low p x x' y y' =>
    cases bc with
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
    | low q _ _ z z' =>
      obtain ⟨_,r,s⟩ := S.triple p q
      refine ⟨_, .low r _ _ _ _, ?_⟩
      have h := A.laws.1 p r q s x y z
      have h' := A.laws.1 p r q s x' y' z'
      dsimp only at h h'
      rw [h,h']
      exact .low s _ _ _ _
  | top h =>
    cases bc with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top => exact ⟨_,.top h _ _ _,.top h _ _ _⟩

/-- Both compositions of a matching rectangle produce the same boundary. -/ theorem rect {i j a b c e f g h l} (ij : i < j) (ab : A.Join j a b f)
    (ce : A.Join j c e g) (ac : A.Join i a c h) (be : A.Join i b e l) :
    ∃ k, A.Join i f g k ∧ A.Join j h l k := by
  have lt : i.val < d := Nat.lt_of_lt_of_le ij (Nat.le_of_lt_succ (A.bound ab))
  cases ab with
  | low p x x' y y' =>
    cases ce with
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
    | low q z z' w w' =>
      cases ac with
      | top h => exact (Nat.ne_of_lt lt h).elim
      | low r =>
        cases be with
        | top h => exact (Nat.ne_of_lt lt h).elim
        | low s =>
          obtain ⟨_,t,u⟩ := S.rect ij p q r s
          refine ⟨_,.low t _ _ _ _,?_⟩
          have l := A.laws.2 ij p q t r s u x y z w
          have l' := A.laws.2 ij p q t r s u x' y' z' w'
          dsimp only at l l'
          rw [l,l']
          exact .low u _ _ _ _
  | top h =>
    cases ce with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top =>
      cases ac with
      | top s => exact (Nat.ne_of_lt lt s).elim
      | low r =>
        cases be with
        | top s => exact (Nat.ne_of_lt lt s).elim
        | low s =>
          cases S.unique r s
          exact ⟨_,.low r _ _ _ _,.top h _ _ _⟩

/-- The signature on pairs of parallel cells. -/ def next : Signature A.Ends (d+1) directions :=
  ⟨A.Join,A.bound,A.unique,A.triple,A.rect⟩

end Layer
/-- An extension in a single degree uses only products of like-dimensional
cells. A term has no nullary operation. -/
inductive Term (S : Signature B d directions) (G : B → Type u) : B → Type u
  | gen {a} (x : G a) : Term S G a
  | mul {i a b c} (p : S.P i a b c) : Term S G a → Term S G b → Term S G c

variable {G : B → Type u}

/-- Congruence generated by associativity and rectangular interchange. -/
inductive Eqn : ∀ {a}, Term S G a → Term S G a → Prop
  | same {a} (p : Term S G a) : Eqn p p
  | sym {a} {x y : Term S G a} : Eqn x y → Eqn y x
  | seq {a} {x y z : Term S G a} : Eqn x y → Eqn y z → Eqn x z
  | cong {i a b c} (p : S.P i a b c) {x x' : Term S G a} {y y' : Term S G b} :
    Eqn x x' → Eqn y y' → Eqn (.mul p x y) (.mul p x' y')
  | assoc {i a b c d e f} (p : S.P i a b d) (q : S.P i d c f)
      (r : S.P i b c e) (s : S.P i a e f) (x : Term S G a) (y : Term S G b) (z : Term S G c) :
    Eqn (.mul q (.mul p x y) z) (.mul s x (.mul r y z))
  | exchange {i j a b c d e f g h k} (ij : i < j)
      (p : S.P j a b e) (q : S.P j c d f) (r : S.P i e f k)
      (s : S.P i a c g) (t : S.P i b d h) (u : S.P j g h k)
      (x : Term S G a) (y : Term S G b) (z : Term S G c) (w : Term S G d) :
    Eqn (.mul r (.mul p x y) (.mul q z w)) (.mul u (.mul s x z) (.mul t y w))

/-- Equality of formal composites modulo the strict laws. -/ def laws (S : Signature B d directions) (G : B → Type u) (a : B) : Setoid (Term S G a) :=
  ⟨Eqn,⟨.same,.sym,.seq⟩⟩

/-- The product on equivalence classes of terms. -/ def node {i a b c} (p : S.P i a b c) :
    Quotient (laws S G a) → Quotient (laws S G b) → Quotient (laws S G c) :=
  Quotient.lift₂ (fun x y => Quotient.mk _ (.mul p x y))
    (fun _ _ _ _ h k => Quotient.sound (Eqn.cong p h k))

/-- The free nonunital layer on generators at all prescribed boundaries. -/
def free (S : Signature B d directions) (G : B → Type u) : Layer S where
  X a := Quotient (laws S G a)
  op p := node p
  laws := by
    constructor
    · intro i a b c d e f p q r s x y z
      exact Quotient.inductionOn₃ x y z fun _ _ _ => Quotient.sound (Eqn.assoc p q r s _ _ _)
    · intro i j a b c d e f g h k ij p q r s t u x y z w
      induction w using Quotient.inductionOn with | _ w =>
      exact Quotient.inductionOn₃ x y z fun _ _ _ =>
        Quotient.sound (Eqn.exchange ij p q r s t u _ _ _ w)

/-- The class of an atomic term. -/ def includeGen (S : Signature B d directions) {a} (x : G a) : (free S G).X a :=
  Quotient.mk (laws S G a) (.gen x)
end WeakUnits.Cells

namespace WeakUnits.Cells.Plane
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next}
/-- A cell together with the boundary over which it lies. -/ structure Piece (A : Layer S) where
  wall : B
  val : A.X wall

/-- An allowed composition, with the three full boundaries. -/
inductive Product (A : Layer S) (i : Fin 4) : Piece A → Piece A → Piece A → Prop
  | join {a b c : B} (p : S.P i a b c) (x : A.X a) (y : A.X b) :
    Product A i ⟨a,x⟩ ⟨b,y⟩ ⟨c,A.op p x y⟩

/-- Horizontal multiplication of pieces. -/ abbrev H (a b c : Piece A) := Product A 0 a b c
/-- Vertical multiplication of pieces. -/ abbrev Vt (a b c : Piece A) := Product A 1 a b c

namespace Piece
variable {L : Layer A.next}
/-- The source cell with its boundary. -/ abbrev src (x : Piece L) : Piece A := ⟨x.wall.wall,x.wall.src⟩
/-- The target cell with its boundary. -/ abbrev tgt (x : Piece L) : Piece A := ⟨x.wall.wall,x.wall.tgt⟩
end Piece
/-- A two-dimensional term with its boundary. -/ abbrev Tile (G : U.Ends → Type) := Piece (free U.next G)
variable {G : U.Ends → Type}
namespace Tile
/-- A single generating box as a tile. -/ abbrev symbol {w : U.Ends} (g : G w) : Tile G := ⟨w,includeGen U.next g⟩
end Tile

/-- The facts about paths needed to compare vertical and horizontal splits. -/
structure Widths (U : Layer (objects O).next) where
  len : Piece U → Nat
  pos : ∀ x, 0 < len x
  add : ∀ {x y z}, H x y z → len z = len x + len y
  cut : ∀ {x y u v z}, H x y z → H u v z → len x = len u → x = u ∧ y = v

namespace Wiring.Address
/-- The address of a wire as a finite list of child indices. -/ abbrev Name := List Nat
/-- The ordered list of wire addresses. -/ abbrev Forest := List Name
/-- Append each new child index to a given address. -/ def children (a : Name) (n : Nat) : Forest := (List.range n).map (fun j => a ++ [j])
/-- The first wire address, or the empty address for an empty list. -/ def first (l : Forest) : Name := l.headD []
/-- One root address for each input wire. -/ def roots (D : Widths U) (x : Tile G) : Forest := children [] (D.len x.src)
end Wiring.Address
end WeakUnits.Cells.Plane

namespace WeakUnits.Cells.Plane.Ports
open Wiring.Address
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {D : Widths U} {x y z : Tile G} {l m n : Forest}
    {P Q : Name → Name → Prop}
/-- Read the ith wire address, defaulting to the empty address. -/ def atWire (l : Forest) (i : Nat) : Name := l[i]?.getD []
/-- All input and output wires of a box are mutually incident. -/ def clique (l m : Forest) (a b : Name) := (a ∈ l ∨ a ∈ m) ∧ (b ∈ l ∨ b ∈ m)

/-- At a box, give its output wires new addresses below the first
input. Every pair of incident wires, including a repeated wire, is an edge. -/
inductive Draw (D : Widths U) : Tile G → Forest → Forest → (Name → Name → Prop) → Prop
  | box {w} (g : G w) (l : Forest) (p : l.length = D.len (Tile.symbol g).src) :
    Draw D (Tile.symbol g) l (children (first l) (D.len (Tile.symbol g).tgt))
      (clique l (children (first l) (D.len (Tile.symbol g).tgt)))
  | across {x y z : Tile G} {l r m s P Q} : H x y z →
    Draw D x l m P → Draw D y r s Q →
    Draw D z (l ++ r) (m ++ s) (fun a b => P a b ∨ Q a b)
  | down {x y z : Tile G} {l m n P Q} : Vt x y z →
    Draw D x l m P → Draw D y m n Q → Draw D z l n (fun a b => P a b ∨ Q a b)

/-- Every two vertices of the wire graph are joined by a path. -/ def Reachable (P : Name → Name → Prop) :=
  ∀ ⦃a b⦄, P a a → P b b → Nonempty (Obstruction.Route P a b)

/-- The input addresses determine a unique output and incidence graph. -/ theorem wire_graph (D : Widths U) (x : Tile G) :
    ∃ m P, Draw D x (roots D x) m P ∧
      ∀ n Q, Draw D x (roots D x) n Q → n = m ∧ Q = P :=
  by sorry

/-- The graph is connected precisely when the term has no horizontal split. -/ theorem no_seam (v : Draw D x (roots D x) m P) :
    Reachable P ↔ ∀ a b, ¬ H a b x := by
  sorry

/-- A horizontal factorization with k wires in the first input. -/ def AtSeam (D : Widths U) (x : Tile G) (k : Nat) :=
  ∃ a b, H a b x ∧ D.len a.src = k

variable {i j k : Nat}
/-- Two inputs are connected exactly when no seam separates them. -/ theorem input_paths (d : Draw D x (roots D x) m P) (p : i ≤ j) (q : j < D.len x.src) :
    Nonempty (Obstruction.Route P (atWire (roots D x) i) (atWire (roots D x) j)) ↔
      ∀ k, i < k → k ≤ j → ¬ AtSeam D x k := by
  sorry

/-- Disconnected adjacent inputs determine a unique horizontal factorization at their common cut. -/
theorem one_cut (d : Draw D x (roots D x) m P) (a : 0 < k) (b : k < D.len x.src) :
    (¬ Nonempty (Obstruction.Route P (atWire (roots D x) (k-1)) (atWire (roots D x) k))) ↔
    ∃ u v, H u v x ∧ D.len u.src = k ∧
      ∀ u' v', H u' v' x → D.len u'.src = k → u' = u ∧ v' = v := by
  sorry

end WeakUnits.Cells.Plane.Ports
