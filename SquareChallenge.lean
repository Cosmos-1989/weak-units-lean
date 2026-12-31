module
public import Std
@[expose] public section
/-! # The square of Example 10.2
All labels live in a typed free quotient. The integer boundary test
uses arbitrary finite sums of triangles of the whole refinement order.
The two choices in each direction are indexed by false and true. -/

namespace WeakUnits.Pasting
/-- A map [m] → [n]. Repetition, skipped vertices and constant maps are allowed. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n : Nat}
/-- Image of the initial vertex. -/
def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
/-- The image of the final vertex. -/
def last (f : Arrow m n) := f.atV m (Nat.le_refl _)
end Arrow
end WeakUnits.Pasting

namespace WeakUnits.Theta
open Pasting (Arrow)
variable {m n : Nat}
namespace Support.Ordinal
/-- An ordinal map is active when it preserves both endpoints. -/
def Active (f : Arrow m n) : Prop := f.first = 0 ∧ f.last = n
end Support.Ordinal
namespace Positive
/-- A strictly increasing ordinal map. -/
def Increasing (f : Arrow m n) :=
  ∀ i j hi hj, i < j → f.atV i hi < f.atV j hj
namespace Increasing
/-- A strictly increasing map crosses a nonempty interval at each step. -/
theorem step {f : Arrow m n} (h : Increasing f) (i : Fin m) :
    f.atV i.val (Nat.le_of_lt i.isLt) < f.atV (i.val+1) i.isLt :=
  h _ _ _ _ (Nat.lt_succ_self _)
end Increasing
end Positive
end WeakUnits.Theta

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
/-- Products on boundaries, specified by their graph. Given just the
adjacent matches, the two evaluations must have a common output. -/
structure Signature (B : Type u) (d : Nat) (directions : Nat := 4) where
  P : Fin directions → B → B → B → Prop
  below : ∀ {i a b c}, P i a b c → i.val < d
  unique : ∀ {i a b c f}, P i a b c → P i a b f → c = f
  triple : ∀ {i a b c e f}, P i a b e → P i b c f →
    ∃ g, P i e c g ∧ P i a f g
  rect : ∀ {i j a b c d e f g h}, i < j → P j a b e → P j c d f →
    P i a c g → P i b d h → ∃ k, P i e f k ∧ P j g h k

variable {B : Type u} {d directions : Nat} {S : Signature B d directions}

/-- Cells over a prescribed boundary with all strict product laws. -/
structure Layer (S : Signature B d directions) where
  X : B → Type u
  op : Ops X S.P
  laws : Strict (P := S.P) (Y := X) op

/-- No products of objects are required in degree zero. -/
def initial (directions : Nat := 4) : Signature PUnit.{u+1} 0 directions where
  P _ _ _ _ := False
  below h := False.elim h
  unique h := False.elim h
  triple h := False.elim h
  rect _ h := False.elim h

/-- A set viewed as a layer of objects. -/
def objects (O : Type u) (directions : Nat := 4) : Layer (initial directions) where
  X _ := O
  op h := False.elim h
  laws := ⟨fun h => False.elim h,fun _ h => False.elim h⟩

namespace Layer
variable (A : Layer S)

/-- Two parallel d-cells. In dimension zero these are any two objects. -/
structure Ends where
  wall : B
  src : A.X wall
  tgt : A.X wall

/-- Boundary composition in the next dimension. -/
inductive Join : Fin directions → A.Ends → A.Ends → A.Ends → Prop
  | low {i a b c} (p : S.P i a b c) (x x' : A.X a) (y y' : A.X b) :
    Join i ⟨a,x,x'⟩ ⟨b,y,y'⟩ ⟨c,A.op p x y,A.op p x' y'⟩
  | top {i : Fin directions} (hi : i.val = d) {a} (x y z : A.X a) :
    Join i ⟨a,x,y⟩ ⟨a,y,z⟩ ⟨a,x,z⟩

/-- Every admissible direction lies below the next dimension. -/
theorem bound {i a b c} (p : A.Join i a b c) : i.val < d+1 := by
  cases p with
  | low p => exact Nat.lt_succ_of_lt (S.below p)
  | top h => exact Nat.lt_succ_of_le (Nat.le_of_eq h)

/-- Two composable boundaries have a unique composite boundary. -/
theorem unique {i a b c f} (p : A.Join i a b c) (q : A.Join i a b f) : c = f := by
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

/-- Both compositions of a matching rectangle produce the same boundary. -/
theorem rect {i j a b c e f g h l} (ij : i < j) (ab : A.Join j a b f)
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

/-- The signature on pairs of parallel cells. -/
def next : Signature A.Ends (d+1) directions :=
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

/-- Equality of formal composites modulo the strict laws. -/
def laws (S : Signature B d directions) (G : B → Type u) (a : B) : Setoid (Term S G a) :=
  ⟨Eqn,⟨.same,.sym,.seq⟩⟩

/-- The product on equivalence classes of terms. -/
def node {i a b c} (p : S.P i a b c) :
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

/-- The class of an atomic term. -/
def includeGen (S : Signature B d directions) {a} (x : G a) : (free S G).X a :=
  Quotient.mk (laws S G a) (.gen x)
end WeakUnits.Cells

namespace WeakUnits.Cells.Native
variable {B C : Type} {d directions : Nat} {S : Signature B d directions}
    {i : Fin directions} {a b c : B} {A : Layer S}
/-- The boundary with the stated source and target. -/
abbrev bd (u v : A.X a) : A.Ends := ⟨a,u,v⟩

/-- A pair of boundary products in a lower direction. -/
abbrev low (p : S.P i a b c) (r s : A.X a) (t u : A.X b) :
    A.next.P i (bd r s) (bd t u) (bd (A.op p r t) (A.op p s u)) :=
  Layer.Join.low p r s t u

/-- Concatenation at the top available direction. -/
abbrev high (h : d < directions) (p q r : A.X a) :
    A.next.P ⟨d,h⟩ (bd p q) (bd q r) (bd p r) :=
  Layer.Join.top (A := A) (i := ⟨d,h⟩) rfl p q r
end WeakUnits.Cells.Native

namespace WeakUnits.Cells.Plane
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next}
/-- An individual cell with all its boundary data. -/
structure Piece (A : Layer S) where
  wall : B
  val : A.X wall

/-- The partial product. Neither identities nor a value on unmatched
    boundaries are included. -/
inductive Product (A : Layer S) (i : Fin 4) : Piece A → Piece A → Piece A → Prop
  | join {a b c : B} (p : S.P i a b c) (x : A.X a) (y : A.X b) :
    Product A i ⟨a,x⟩ ⟨b,y⟩ ⟨c,A.op p x y⟩

/-- Horizontal multiplication of pieces. -/
abbrev H (a b c : Piece A) := Product A 0 a b c
/-- Vertical multiplication of pieces. -/
abbrev Vt (a b c : Piece A) := Product A 1 a b c
/-- A two-dimensional term with its boundary. -/
abbrev Tile (G : U.Ends → Type) := Piece (free U.next G)
namespace PathCode
/-- The free layer of paths on the edge family. -/
abbrev paths (E : (objects O).Ends → Type) := free (objects O).next E
end PathCode

namespace Tiling
open Theta Theta.Positive
variable {G : U.Ends → Type} {x : Tile G} {m n : Nat}
/-- Keep all interval labels. The endpoints alone need not determine
a factor. The multiplication law singles out the composite of any
consecutive block. -/
structure Blocks (R : Tile G → Tile G → Tile G → Prop) (n : Nat) where
  get : ∀ {a b : Nat}, a < b → b ≤ n → Tile G
  split : ∀ {a b c : Nat} (p : a < b) (q : b < c) (r : c ≤ n),
    R (get p (Nat.le_trans (Nat.le_of_lt q) r)) (get q r) (get (Nat.lt_trans p q) r)

namespace Blocks
variable {R : Tile G → Tile G → Tile G → Prop}

/-- The piece in the ith elementary interval. -/
def single (s : Blocks R n) (i : Fin n) := s.get (Nat.lt_succ_self i.val) i.isLt

/-- The composite over the whole nonempty string. -/
def all (s : Blocks R n) (w : 0 < n) := s.get w (Nat.le_refl _)
end Blocks
/-- A strictly increasing map of cuts preserving both endpoints. -/
structure Select (m n : Nat) where
  map : Pasting.Arrow m n
  strict : Increasing map
  ends : Support.Ordinal.Active map
/-- A proper vertical presentation of the tile into at least two rows. -/
structure StringOf (x : Tile G) where
  len : Nat
  long : 1 < len
  rows : Blocks Vt len
  total : rows.all (Nat.lt_trans Nat.zero_lt_one long) = x

/-- A subdivision of the rows preserving each coarse row composite. -/
def ColumnRefines (a b : StringOf x) : Prop :=
  ∃ f : Select a.len b.len, ∀ i : Fin a.len,
    a.rows.single i = b.rows.get (f.strict.step i) (f.map.bound _ i.isLt)
end Tiling
end WeakUnits.Cells.Plane

namespace WeakUnits.Cells.Plane.SquareExample
open Native
noncomputable section
/-- The four objects of the example. -/
abbrev Point := Fin 4

/-- Use the same witness for the four vertices and all four-valued edge indices. -/
theorem four_positive : NeZero 4 := ⟨by decide⟩

attribute [local instance] four_positive
/-- The one-cell boundary with prescribed endpoints. -/
abbrev ends (i j : Point) := bd (A := objects Point) (a := .unit) i j

/-- Indices of a and b are shifted down by one. -/
inductive Edge : (objects Point).Ends → Type
  | a (i : Fin 4) : Edge (ends 0 1)
  | b (j : Bool) : Edge (ends 1 2)
  | c (k : Fin 4) : Edge (ends 2 3)
  | alpha : Edge (ends 0 2)
  | delta : Edge (ends 1 3)

/-- Paths in the graph of the square example. -/
abbrev paths := PathCode.paths Edge
/-- Paths from i to j. -/
abbrev Path (i j : Point) := paths.X (ends i j)

variable {i j k : Point}

/-- Concatenate two paths. -/
def cat (p : Path i j) (q : Path j k) : Path i k :=
  paths.op (high (A := objects Point) (a := .unit) (by decide) i j k) p q

/-- The four edges from 0 to 1. -/
def a (s : Fin 4) : Path 0 1 := includeGen _ (Edge.a s)
/-- The two edges from 1 to 2. -/
def b (s : Bool) : Path 1 2 := includeGen _ (Edge.b s)
/-- The four edges from 2 to 3. -/
def c (s : Fin 4) : Path 2 3 := includeGen _ (Edge.c s)
/-- The direct edge from 0 to 2. -/
def alpha : Path 0 2 := includeGen _ Edge.alpha
/-- The direct edge from 1 to 3. -/
def delta : Path 1 3 := includeGen _ Edge.delta

/-- A parallel pair of paths. -/
abbrev frame (p q : Path i j) := bd (A := paths) (a := ends i j) p q

/-- The generating two-cells with their exact path boundaries. -/
inductive Box : paths.Ends → Type
  | A : Box (frame alpha (cat (a 0) (b false)))
  | J : Box (frame (b false) (b true))
  | D : Box (frame (cat (b true) (c 3)) delta)
  | C (s : Fin 3) : Box (frame (a s.castSucc) (a s.succ))
  | B (s : Fin 3) : Box (frame (c s.castSucc) (c s.succ))

/-- The free layer on the square's generating boxes. -/
abbrev cells := free paths.next Box
/-- The two-cells between the given paths. -/
abbrev Disk (p q : Path i j) := cells.X (frame p q)
/-- A two-cell together with its frame. -/
abbrev Word := Tile Box

variable {p q r : Path i j} {u v : Path j k}

/-- Package a two-cell with its frame. -/
def piece (x : Disk p q) : Word := ⟨_,x⟩

/-- The atomic two-cell of a generating box. -/
def gen (g : Box (frame p q)) : Disk p q := includeGen _ g

/-- Compose two rows in order. -/
def stack (x : Disk p q) (y : Disk q r) : Disk p r :=
  cells.op (high (A := paths) (by decide) p q r) x y

/-- Put two boxes side by side. -/
def tensor (x : Disk p q) (y : Disk u v) : Disk (cat p u) (cat q v) :=
  cells.op (low (A := paths)
    (high (A := objects Point) (a := .unit) (by decide) i j k) p q u v) x y

/-- Select either interior cut of a three-step chain. -/
def cut : Bool → Point
  | false => 1
  | true => 2

/-- The part of the C-chain before the chosen cut. -/
def Chead : (i : Bool) → Disk (a 0) (a (cut i))
  | false => gen (.C 0)
  | true => stack (gen (.C 0)) (gen (.C 1))

/-- The part of the C-chain after the chosen cut. -/
def Ctail : (i : Bool) → Disk (a (cut i)) (a 3)
  | false => stack (gen (.C 1)) (gen (.C 2))
  | true => gen (.C 2)

/-- The full C-chain. -/
def Call := stack (Chead false) (Ctail false)
/-- The part of the B-chain before the chosen cut. -/
def Bhead : (i : Bool) → Disk (c 0) (c (cut i))
  | false => gen (.B 0)
  | true => stack (gen (.B 0)) (gen (.B 1))

/-- The part of the B-chain after the chosen cut. -/
def Btail : (i : Bool) → Disk (c (cut i)) (c 3)
  | false => stack (gen (.B 1)) (gen (.B 2))
  | true => gen (.B 2)

/-- The full B-chain. -/
def Ball := stack (Bhead false) (Btail false)
/-- The box that expands the direct edge from 0 to 2. -/
def A := gen Box.A
/-- The central unary box. -/
def J := gen Box.J
/-- The box contracting the last two edges to the direct edge from 1 to 3. -/
def D := gen Box.D

/-- The first row at cut k of the B-chain. -/
def first (k : Bool) := piece (tensor A (Bhead k))
/-- The row containing J between the two chains. -/
def middle (i k : Bool) := piece (tensor (tensor (Chead i) J) (Btail k))
/-- The last row at cut i of the C-chain. -/
def last (i : Bool) := piece (tensor (Ctail i) D)

/-- The composite of the first two rows. -/
def upper (i : Bool) := piece (tensor (stack A (tensor (Chead i) J)) Ball)
/-- The composite of the last two rows. -/
def lower (k : Bool) := piece (tensor Call (stack (tensor J (Btail k)) D))

namespace Check
open Tiling
variable {x : Word}

/-- The given piece occupies row j. -/
def AtRow (s : StringOf x) (j : Nat) (u : Word) :=
  ∃ h : j < s.len, s.rows.single ⟨j,h⟩ = u

/-- Two families of two-row presentations and their four three-row refinements. -/
structure Corners (x : Word) where
  l : Bool → StringOf x
  r : Bool → StringOf x
  t : Bool → Bool → StringOf x

/-- Index all eight presentations at once. -/
def Corners.node (d : Corners x) : (Bool ⊕ Bool) ⊕ (Bool × Bool) → StringOf x
  | .inl (.inl k) => d.l k
  | .inl (.inr i) => d.r i
  | .inr (i,k) => d.t i k

/-- The prescribed lengths and labels of the eight presentations. -/
def Corners.labels (d : Corners x) :=
  (∀ k, (d.l k).len = 2 ∧ AtRow (d.l k) 0 (first k) ∧ AtRow (d.l k) 1 (lower k)) ∧
  (∀ i, (d.r i).len = 2 ∧ AtRow (d.r i) 0 (upper i) ∧ AtRow (d.r i) 1 (last i)) ∧
  ∀ i k, (d.t i k).len = 3 ∧ AtRow (d.t i k) 0 (first k) ∧
    AtRow (d.t i k) 1 (middle i k) ∧ AtRow (d.t i k) 2 (last i)

/-- Each three-row presentation refines both incident two-row presentations. -/
def Corners.edges (d : Corners x) :=
  ∀ i k, ColumnRefines (d.l k) (d.t i k) ∧ ColumnRefines (d.r i) (d.t i k)

/-- The signed sum on two edges through a common refinement. -/
def segmentValue (d : Corners x) (c : StringOf x → StringOf x → Int) (i k : Bool) :=
  c (d.l k) (d.t i k) - c (d.r i) (d.t i k)

/-- The oriented sum around the subdivided square. -/
def around (d : Corners x) (c : StringOf x → StringOf x → Int) :=
  segmentValue d c false false - segmentValue d c false true +
    (segmentValue d c true true - segmentValue d c true false)

/-- Edge values add on every composable pair of refinements. -/
def Additive (c : StringOf x → StringOf x → Int) :=
  ∀ a b d, ColumnRefines a b → ColumnRefines b d → c a d = c a b + c b d

/-- A triangle given by two consecutive refinements. -/
structure Face (x : Word) where
  a : StringOf x
  b : StringOf x
  d : StringOf x
  left : ColumnRefines a b
  right : ColumnRefines b d

/-- Evaluate an edge function on the boundary of an integral sum of triangles. -/
def boundary (c : StringOf x → StringOf x → Int) : List (Int × Face x) → Int
  | [] => 0
  | (m,t) :: u => m * (c t.b t.d - c t.a t.d + c t.a t.b) + boundary c u

/-- A multiple of the square is an integral boundary as tested by all edge functions. -/
def Bounds (d : Corners x) (n : Int) :=
  ∃ u : List (Int × Face x), ∀ c, n * around d c = boundary c u

/-- The specified binary products giving the common composite. -/
def FixedProducts (x : Word) :=
  (∀ i k, Vt (first k) (middle i k) (upper i) ∧ Vt (middle i k) (last i) (lower k)) ∧
  (∀ k, Vt (first k) (lower k) x) ∧ ∀ i, Vt (upper i) (last i) x

/-- The fixed products determine a unique composite. -/
theorem unique_word {x y : Word} (h : FixedProducts x) (k : FixedProducts y) : x = y :=
  by sorry

/-- The eight distinct presentations support a cycle with an integral cocycle of period one. -/
theorem square :
    ∃ x : Word, FixedProducts x ∧ (∀ y z, ¬ H y z x) ∧
      (∀ a : StringOf x, a.len = 2 ∨ a.len = 3) ∧
      (∀ a b e : StringOf x, ColumnRefines a b → ColumnRefines b e → a = b ∨ b = e) ∧
      ∃ d : Corners x, d.labels ∧ d.edges ∧ Function.Injective d.node ∧
        (∀ f : StringOf x → Int, around d (fun a b => f b - f a) = 0) ∧
        (∃ c, Additive c ∧ around d c = 1) ∧
        ∀ n : Int, Bounds d n ↔ n = 0 :=
  by sorry

/-- An additive function of period one rules out every nonzero bounding multiple. -/
theorem no_multiple {d : Corners x} {c : StringOf x → StringOf x → Int}
    (h : Additive c) (w : around d c = 1) (n : Int) : Bounds d n ↔ n = 0 := by
  sorry

/-- With only degenerate triangles the boundary test reduces to edge functions vanishing on identities. -/
theorem collapsed (d : Corners x)
    (h : ∀ a b e : StringOf x, ColumnRefines a b → ColumnRefines b e → a = b ∨ b = e)
    (n : Int) :
    Bounds d n ↔ ∀ c : StringOf x → StringOf x → Int, (∀ s, c s s = 0) → n * around d c = 0 := by
  sorry

end Check
end
end WeakUnits.Cells.Plane.SquareExample
