module
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-! # The substitution on classifying spaces of typed string orders

All nonempty intervals keep their row labels. The refinement order therefore
uses the actual typed words, including repeated occurrences. The same choice
of unary insertions gives the nullhomotopies and the strict factor bound.
-/
noncomputable section
-- Use Lean’s equality decision on dependent pairs in both cost functions.
attribute [local instance 2100] instDecidableEqSigma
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
variable (Y : Layer S) (v : ∀ a, G a → Y.X a)

/-- Evaluate expressions by interpreting each generator in the given layer. -/
def eval : ∀ {a}, Term S G a → Y.X a
  | _, .gen x => v _ x
  | _, .mul p x y => Y.op p (eval x) (eval y)

/-- Evaluation respects the congruence of strict products. -/
theorem eval_eq {a} {x y : Term S G a} (h : Eqn x y) : eval Y v x = eval Y v y := by
  induction h with
  | same => rfl
  | sym _ ih => exact ih.symm
  | seq _ _ ih jh => exact ih.trans jh
  | cong _ _ _ ih jh => simp only [eval,ih,jh]
  | assoc p q r s => exact Y.laws.1 p q r s _ _ _
  | exchange ij p q r s t u => exact Y.laws.2 ij p q r s t u _ _ _ _

/-- The map on free cells induced by the interpretation. -/
def extension (a) : (free S G).X a → Y.X a :=
  Quotient.lift (eval Y v) (fun _ _ h => eval_eq Y v h)

/-- A map over the fixed lower skeleton. -/
def Preserves (Y Z : Layer S) (f : ∀ a, Y.X a → Z.X a) : Prop :=
  ∀ {i a b c} (p : S.P i a b c) (x : Y.X a) (y : Y.X b),
    f c (Y.op p x y) = Z.op p (f a x) (f b y)

/-- An interpretation extends uniquely to a product-preserving map. -/
theorem free_extension :
    Preserves (free S G) Y (extension Y v) ∧
    (∀ a (x : G a), extension Y v a (includeGen S x) = v a x) ∧
    ∀ f : ∀ a, (free S G).X a → Y.X a, Preserves (free S G) Y f →
      (∀ a (x : G a), f a (includeGen S x) = v a x) → f = extension Y v := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro i a b c p x y
    exact Quotient.inductionOn₂ x y fun _ _ => rfl
  · intro f h gen
    funext a x
    induction x using Quotient.inductionOn with | _ x =>
    induction x with
    | gen z => exact gen _ z
    | mul p x y ih jh =>
      exact (h p (Quotient.mk _ x) (Quotient.mk _ y)).trans
        (congr (congrArg (Y.op p) ih) jh)
end WeakUnits.Cells

namespace WeakUnits.Cells.Plane
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i : Fin 4}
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

namespace Piece
variable {L : Layer A.next}
/-- The source cell with its boundary. -/
abbrev src (x : Piece L) : Piece A := ⟨x.wall.wall,x.wall.src⟩
/-- The target cell with its boundary. -/
abbrev tgt (x : Piece L) : Piece A := ⟨x.wall.wall,x.wall.tgt⟩
end Piece
/-- A two-dimensional term with its boundary. -/
abbrev Tile (G : U.Ends → Type) := Piece (free U.next G)
variable {G : U.Ends → Type}
namespace Tile
/-- A single generating box as a tile. -/
abbrev symbol {w : U.Ends} (g : G w) : Tile G := ⟨w,includeGen U.next g⟩
end Tile
variable {V : Layer U.next} {K : U.Ends → Type}
section
variable {a b c x y z t u v w : Piece A}

namespace Product

/-- A pair of pieces has at most one product in each direction. -/
theorem unique (p : Product A i x y z) (q : Product A i x y t) : z = t := by
  cases p with
  | join p =>
    cases q with
    | join q => cases S.unique p q; rfl

/-- Reassociate three composable pieces. -/
theorem assoc (p : Product A i x y a) (q : Product A i a z b)
    (s : Product A i y z c) : Product A i x c b := by
  cases p with
  | join p x y =>
    cases q with
    | join q _ z =>
      cases s with
      | join s =>
        obtain ⟨_,r,t⟩ := S.triple p s
        cases S.unique r q
        have e := A.laws.1 p q s t x y z
        dsimp only at e
        rw [e]
        exact .join t _ _
end Product
end
section
variable {L : Layer A.next} {x y z w t : Piece L}
namespace Product

/-- Sources and targets of a lower product are the corresponding products of faces. -/
theorem faces (p : Product L i x y z) (k : i.val < d) :
    Product A i x.src y.src z.src ∧ Product A i x.tgt y.tgt z.tgt := by
  cases p with
  | join p =>
    cases p with
    | low q => exact ⟨.join q _ _,.join q _ _⟩
    | top t => exact (Nat.ne_of_lt k t).elim

/-- A top product matches at the middle face and retains the outer faces. -/
theorem ends (p : Product L i x y z) (k : i.val = d) :
    z.src = x.src ∧ x.tgt = y.src ∧ z.tgt = y.tgt := by
  cases p with
  | join p =>
    cases p with
    | low q => exact (Nat.ne_of_lt (S.below q) k).elim
    | top => exact ⟨rfl,rfl,rfl⟩

/-- Pieces with matching ends admit a top product. -/
theorem along (k : i.val = d) (e : x.tgt = y.src) : ∃ z, Product L i x y z := by
  rcases x with ⟨⟨a,r,s⟩,x⟩
  rcases y with ⟨⟨b,t,u⟩,y⟩
  change (⟨a,s⟩ : Piece A) = ⟨b,t⟩ at e
  cases e
  exact ⟨_,.join (Layer.Join.top k r s u) x y⟩

/-- Concatenation of paths preserves the two outer endpoints. -/
theorem line {x y z : Piece U} (p : H x y z) :
    z.src = x.src ∧ x.tgt = y.src ∧ z.tgt = y.tgt := p.ends rfl

/-- Vertical composition uses the shared path and retains the outer paths. -/
theorem vertical {x y z : Piece V} (p : Vt x y z) :
    z.src = x.src ∧ x.tgt = y.src ∧ z.tgt = y.tgt := p.ends rfl

/-- The two horizontal boundaries compose independently. -/
theorem horizontal {x y z : Piece V} (p : H x y z) :
    H x.src y.src z.src ∧ H x.tgt y.tgt z.tgt := p.faces (by decide)

end Product
end
/-- The facts about paths needed to compare vertical and horizontal splits. -/
structure Widths (U : Layer (objects O).next) where
  len : Piece U → Nat
  pos : ∀ x, 0 < len x
  add : ∀ {x y z}, H x y z → len z = len x + len y
  cut : ∀ {x y u v z}, H x y z → H u v z → len x = len u → x = u ∧ y = v

namespace PathCode
variable {E : (objects O).Ends → Type} {a : (objects O).Ends}
/-- The free layer of paths on the edge family. -/
abbrev paths (E : (objects O).Ends → Type) := free (objects O).next E

/-- Read the list of generating edges of a path expression. -/
def spelling : ∀ {a}, Term (objects O).next E a → List (Sigma E)
  | _, .gen y => [⟨_,y⟩]
  | _, .mul _ u v => spelling u ++ spelling v

/-- The path equations preserve the edge list. -/
theorem invariant {x y : Term (objects O).next E a} (e : Eqn x y) :
    spelling x = spelling y := by
  induction e with
  | same => rfl
  | sym _ ih => exact ih.symm
  | seq _ _ ih jh => exact ih.trans jh
  | cong _ _ _ ih jh => simp only [spelling,ih,jh]
  | assoc => exact List.append_assoc _ _ _
  | exchange ij p =>
    exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le ij
      (Nat.le_of_lt_succ ((objects O).next.below p)))).elim

/-- Recover the ordered list of edges of a free path. -/
def word (x : Piece (paths E)) : List (Sigma E) :=
  Quotient.lift spelling (fun _ _ h => invariant h) x.val

/-- The path of a single edge. -/
def edge (e : Sigma E) : Piece (paths E) := ⟨_,includeGen _ e.2⟩

/-- The path represented by an expression, with its endpoints. -/
def reads (x : Term (objects O).next E a) : Piece (paths E) :=
  ⟨a,Quotient.mk _ x⟩

variable {x y z : Piece (paths E)}

/-- Concatenating paths appends their edge lists. -/
theorem cat (p : H x y z) : word z = word x ++ word y := by
  cases p with
  | join _ x y => exact Quotient.inductionOn₂ x y (fun _ _ => rfl)

/-- A nonempty sequence of edges composes to the given path. -/
inductive Spells : List (Sigma E) → Piece (paths E) → Prop
  | single (e : Sigma E) : Spells [e] (edge e)
  | cons (e : Sigma E) {s : List (Sigma E)} {x y : Piece (paths E)} :
    Spells s x → H (edge e) x y → Spells (e :: s) y

namespace Spells
variable {s t : List (Sigma E)}

/-- A spelling contains at least one edge. -/
theorem pos (p : Spells s x) : 0 < s.length := by cases p <;> exact Nat.zero_lt_succ _

/-- An edge list spells at most one path. -/
theorem unique (p : Spells s x) (q : Spells s y) : x = y := by
  induction p generalizing y with
  | single =>
    cases q with
    | single => rfl
    | cons _ r => exact (Nat.lt_irrefl 0 r.pos).elim
  | cons _ r t ih =>
    cases q with
    | single => exact (Nat.lt_irrefl 0 r.pos).elim
    | cons _ h k => cases ih h; exact t.unique k

/-- Spelling respects concatenation. -/
theorem append (p : Spells s x) (q : Spells t y) (r : H x y z) : Spells (s ++ t) z := by
  induction p generalizing z with
  | single => exact .cons _ q r
  | cons e _ u ih =>
    obtain ⟨a,v⟩ := Product.along (i := 0) rfl (u.line.2.2.symm.trans r.line.2.1)
    exact .cons e (ih v) (u.assoc r v)

end Spells

/-- Every path is spelled by its edge list. -/
theorem spelled (x : Piece (paths E)) : Spells (word x) x := by
  rcases x with ⟨a,x⟩
  induction x using Quotient.inductionOn with | _ x =>
  induction x with
  | gen e => exact .single ⟨_,e⟩
  | @mul i a b c p x y hx hy =>
    obtain rfl : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((objects O).next.below p)))
    exact hx.append hy (.join (A := paths E) p (Quotient.mk _ x) (Quotient.mk _ y))

end PathCode
namespace PathCode
variable {E : (objects O).Ends → Type}

/-- The edge list determines the path and its endpoints. -/
theorem word_injective : Function.Injective (word (E := E)) := by
  intro x y e
  have q := spelled x
  rw [e] at q
  exact q.unique (spelled y)

/-- Word length gives positive additive widths on paths. -/
def widths (E : (objects O).Ends → Type) : Widths (paths E) where
  len x := (word x).length
  pos x := (spelled x).pos
  add h := (congrArg List.length (cat h)).trans List.length_append
  cut p q h := by
    have t := List.append_inj ((cat p).symm.trans (cat q)) h
    exact ⟨word_injective t.1,word_injective t.2⟩

end PathCode
variable (D : Widths U)
/-- An assignment of a natural number to each generator. -/
structure Weight (G : U.Ends → Type) where
  onGen : ∀ {w}, G w → Nat

namespace Weight
variable (W : Weight G) {w : U.Ends}

/-- Add the generator weights over a formal expression. -/
def raw : ∀ {a}, Term U.next G a → Nat
  | _,.gen g => W.onGen g
  | _,.mul _ x y => raw x + raw y

/-- The weight is invariant under the defining equations. -/
theorem invariant {r s : Term U.next G w} (q : Eqn r s) : W.raw r = W.raw s := by
  induction q with
  | same => rfl
  | sym _ e => exact e.symm
  | seq _ _ e f => exact e.trans f
  | cong _ _ _ e f => simp only [raw,e,f]
  | assoc => exact Nat.add_assoc _ _ _
  | exchange => exact Nat.add_add_add_comm _ _ _ _

/-- The total weight of a tile, independent of its presentation. -/
def count (x : Tile G) : Nat := Quotient.lift W.raw (fun _ _ h => W.invariant h) x.val
/-- Give each generator weight one. -/
def all (G : U.Ends → Type) : Weight G := ⟨fun _ => 1⟩
end Weight
/-- Both boundaries consist of exactly one wire. -/
def unary (x : Tile G) := D.len x.src = 1 ∧ D.len x.tgt = 1
/-- Assign weight zero to unary boxes and one to all other boxes. -/
def branches (G : U.Ends → Type) : Weight G where
  onGen g := if D.len (Tile.symbol g).src = 1 ∧ D.len (Tile.symbol g).tgt = 1 then 0 else 1

/-- The number of branching boxes. -/
abbrev number (x : Tile G) := (branches D G).count x
namespace Panel
/-- There is no horizontal decomposition into two terms. -/
def Seamless (x : Tile G) := ∀ ⦃a b⦄, H a b x → False
end Panel
/-- A fragment may take different row intervals in two adjacent columns.
    Vertical restriction always keeps a single consecutive interval. -/
inductive Subword : Tile G → Tile G → Prop where
  | refl (x : Tile G) : Subword x x
  | left {axis x y z} : Product (free U.next G) axis x y z → Subword x z
  | right {axis x y z} : Product (free U.next G) axis x y z → Subword y z
  | trans {x y z} : Subword x y → Subword y z → Subword x z
  | pair {x y z a b c} : H x y z → H a b c → Subword x a → Subword y b → Subword z c
/-- Replace each generating tile by a term with the same boundary. -/
structure Subst (G K : U.Ends → Type) where
  image : ∀ w, G w → (free U.next K).X w

namespace Subst
variable (f : Subst G K) {x y z : Tile G}

/-- A change of names as a substitution of generators. -/
def rename (f : ∀ w, G w → K w) : Subst G K :=
  ⟨fun w g => includeGen U.next (f w g)⟩

/-- Apply the substitution to every box of a tile. -/
def act (x : Tile G) : Tile K :=
  ⟨x.wall,extension (free U.next K) f.image x.wall x.val⟩
/-- Substitution respects every defined product. -/
theorem products (p : Product (free U.next G) i x y z) :
    Product (free U.next K) i (f.act x) (f.act y) (f.act z) := by
  cases p with
  | join h a b =>
    unfold act
    simp only [(free_extension _ f.image).1 h]
    exact .join h _ _
end Subst
namespace Paths
open scoped Classical

/-- Assign weight one to one named generator and zero elsewhere. -/
def mark (a : Sigma G) : Weight G :=
  ⟨fun g => if (⟨_,g⟩ : Sigma G) = a then 1 else 0⟩

/-- No generator occurs more than once. -/
def Simple (x : Tile G) := ∀ a, (mark a).count x ≤ 1
/-- The generator occurs at least once. -/
def Present (x : Tile G) (a : Sigma G) := 0 < (mark a).count x
variable (D : Widths U)
/-- The box contributes one to the branch count. -/
def branch (a : Sigma G) := (branches D G).onGen a.2 = 1
/-- The numbers of unary layers to insert at each input and output. -/
structure Amount (G : U.Ends → Type) where
  inlet : Sigma G → Nat
  outlet : Sigma G → Nat
end Paths
namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

/-- The endomorphism boundary on a single wire. -/
def loop (e : Sigma E) : (paths E).Ends := ⟨(edge e).wall,(edge e).val,(edge e).val⟩

/-- A family of unary boxes indexed by layer and wire. -/
abbrev Ink (K : (paths E).Ends → Type) := Nat → ∀ e : Sigma E, K (loop e)

/-- The first parameter is the position of the first input wire. -/
inductive Row (A : Ink K) : Nat → Piece (paths E) → Tile K → Prop where
  | single (i : Nat) (e : Sigma E) : Row A i (edge e) (Tile.symbol (A i e))
  | cons {i : Nat} {u v : Piece (paths E)} {x y : Tile K} (e : Sigma E) : Row A (i+1) u x → H (edge e) u v →
    H (Tile.symbol (A i e)) x y → Row A i v y
/-- A block starting at port i and height j. Its height is positive. -/
inductive Sheet (A : Nat → Ink K) (i : Nat) (u : Piece (paths E)) (j : Nat) : Nat → Tile K → Prop
  | one {x : Tile K} : Row (A j) i u x → Sheet A i u j 1 x
  | snoc {n : Nat} {x y z : Tile K} : Sheet A i u j n x → Row (A (j+n)) i u y →
      Vt x y z → Sheet A i u j (n+1) z
/-- At height zero we keep the original tile. No identity is inserted. -/
inductive Front (A : Nat → Ink K) (x : Tile K) : Nat → Tile K → Prop where
  | zero : Front A x 0 x
  | add {n : Nat} {b z : Tile K} : Sheet A 0 x.src 0 n b → Vt b x z → Front A x n z

/-- Add the specified number of unary layers at the output. -/
inductive Back (A : Nat → Ink K) (x : Tile K) : Nat → Tile K → Prop where
  | zero : Back A x 0 x
  | add {n : Nat} {b z : Tile K} : Sheet A 0 x.tgt 0 n b → Vt x b z → Back A x n z
/-- Prepend input layers and append output layers. -/
def Wrap (A B : Nat → Ink K) (m n : Nat) (x z : Tile K) :=
  ∃ y, Front A x m y ∧ Back B y n z
/-- Extend the alphabet by independently named unary boxes. -/
inductive Adjoin (G : (paths E).Ends → Type) : (paths E).Ends → Type where
  | old {w : (paths E).Ends} (g : G w) : Adjoin G w
  | extra (a : Sigma G) (output : Bool) (d i : Nat) (e : Sigma E) : Adjoin G (loop e)

namespace Adjoin
open Paths
variable (R : Amount G) {w : (paths E).Ends}
/-- Use the added boxes for the selected generator and side. -/
def ink (a : Sigma G) (out : Bool) (d : Nat) : Ink (Adjoin G) :=
  fun i e => extra a out d i e

/-- The new image wraps the original generator with the prescribed padding. -/
def Made (g : G w) (x : Tile (Adjoin G)) :=
  Wrap (ink ⟨w,g⟩ false) (ink ⟨w,g⟩ true) (R.inlet ⟨w,g⟩) (R.outlet ⟨w,g⟩) (Tile.symbol (old g)) x
end Adjoin
end Ribbon
namespace Tiling
open Theta Theta.Positive
variable {x y : Tile G} {l m n k : Nat}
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
open Panel Paths
variable {r : Tile K}
/-- Apply a substitution to each row of a vertical string. -/
def replace (f : Subst G K) (a : StringOf x) : StringOf (f.act x) where
  len := a.len
  long := a.long
  rows := {
    get := fun p q => f.act (a.rows.get p q)
    split := fun p q v => f.products (a.rows.split p q v) }
  total := congrArg f.act a.total
/-- A map of strings preserves refinement. -/
def Ordered (u : StringOf x → StringOf r) :=
  ∀ ⦃a b⦄, ColumnRefines a b → ColumnRefines (u a) (u b)

/-- Each step uses one common refinement, varying monotonically with
the input string. On nerves it gives a homotopy with two segments. -/
inductive Steps (x : Tile G) (r : Tile K) :
    Nat → (StringOf x → StringOf r) → (StringOf x → StringOf r) → Prop
  | same (u) : Ordered u → Steps x r 0 u u
  | via {n u v w} (h) : Ordered u → Ordered h →
      (∀ a, ColumnRefines (u a) (h a)) → (∀ a, ColumnRefines (v a) (h a)) →
      Steps x r n v w → Steps x r (n+1) u w
/-- Erasing distinct occurrence names recovers the tile and identifies the two orders of strings. -/
def Names (D : Widths U) (x : Tile G) (y : Tile K) (t : ∀ w, K w → G w) :=
  let p := Subst.rename t
  p.act y = x ∧ Simple y ∧ (Weight.all K).count y = (Weight.all G).count x ∧
  number D y = number D x ∧ Function.Injective (replace p (x := y)) ∧
    Function.Surjective (replace p (x := y)) ∧
    ∀ a b : StringOf y, ColumnRefines (replace p a) (replace p b) ↔ ColumnRefines a b
/-- Transport a presentation along an equality of tiles. -/
def Along {x y : Tile G} (e : x = y) (a : StringOf x) : StringOf y := e ▸ a

namespace Wires
/-- Each crossing keeps its two port numbers. At a vertical
composite the intermediate port must agree exactly. -/
inductive Trail (D : Widths U) : Tile G → Nat → Nat → List (Sigma G) → Prop
  | box {w} (g : G w) {i j} : i < D.len (Tile.symbol g).src →
      j < D.len (Tile.symbol g).tgt → Trail D (Tile.symbol g) i j [⟨w,g⟩]
  | left {x y z i j l} : H x y z → Trail D x i j l → Trail D z i j l
  | right {x y z i j l} : H x y z → Trail D y i j l →
      Trail D z (D.len x.src + i) (D.len x.tgt + j) l
  | next {x y z i j k l m} : Vt x y z → Trail D x i j l →
      Trail D y j k m → Trail D z i k (l ++ m)

/-- Box lists encountered on paths through the diagram. -/
def routes (D : Widths U) (x : Tile G) (l : List (Sigma G)) :=
  ∃ i j, Trail D x i j l
open scoped Classical
/-- A predicate on lists of named boxes. -/
abbrev Lists (G : U.Ends → Type) := List (Sigma G) → Prop

/-- Some path encounters the first box before the second. -/
def precedes (v : Lists G) (a b : Sigma G) :=
  ∃ l m n, v (l ++ a :: (m ++ b :: n))

/-- The box lies upstream of a or downstream of b. -/
def onArm (v : Lists G) (a b c : Sigma G) := precedes v c a ∨ precedes v b c

/-- Two occurring branches in order, possibly equal, with only unary boxes on their outer arms. -/
def admissible (D : Widths U) (x : Tile G) (v : Lists G) (a b : Sigma G) :=
  Simple x ∧ Present x a ∧ Present x b ∧ branch D a ∧ branch D b ∧
    (a = b ∨ precedes v a b) ∧ ∀ ⦃c⦄, onArm v a b c → unary D (Tile.symbol c.2)

/-- A unary occurrence on two paths gets counted only once. -/
def cost (x : Tile G) (v : Lists G) (a b : Sigma G) :=
  Weight.count (G := G) ⟨fun g => if onArm v a b ⟨_,g⟩ then 1 else 0⟩ x

/-- The least cost among admissible branch pairs, with zero cost when there are no branches. -/
def minimum (D : Widths U) (x : Tile G) (n : Nat) :=
  let v := routes D x
  (number D x = 0 ∧ n = 0) ∨ ∃ a b, admissible D x v a b ∧ n = cost x v a b ∧
    ∀ c d, admissible D x v c d → n ≤ cost x v c d

/-- Lexicographic decrease of branch number and minimum cost. -/
def decrease (D : Widths U) (x : Tile G) (y : Tile K) :=
  number D y < number D x ∨ (number D y = number D x ∧
    ∃ m n, minimum D y m ∧ minimum D x n ∧ m < n)
end Wires
section
open PathCode Ribbon
variable {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
/-- Each generator receives exactly its prescribed layers of unary boxes. -/
def Insertions (R : Amount G) (f : Subst G (Adjoin G)) :=
  ∀ {w} (g : G w), Adjoin.Made R g (f.act (Tile.symbol g))
namespace Wires
open scoped Classical

/-- Leave the chosen arms unchanged and pad other boundaries, doubling the amount at an exposed end. -/
def schedule (v : Lists G) (a b : Sigma G) (M : Nat) : Amount G where
  inlet c := if onArm v a b c ∨ c = a then 0 else if ∃ l, v (c :: l) then 2*M else M
  outlet c := if onArm v a b c ∨ c = b then 0 else if ∃ l, v (l ++ [c]) then 2*M else M

/-- Determine padding by a minimum-cost pair of branches with one strictly preceding the other. -/
def optimal (x : Tile G) (R : Amount G) :=
  let v := routes (widths E) x
  ∃ a b, admissible (widths E) x v a b ∧ precedes v a b ∧
    minimum (widths E) x (cost x v a b) ∧
    R = schedule v a b ((Weight.all G).count x + 2)

open CategoryTheory

/-- A single occurrence naming and substitution work on both string orders.
The two maps are induced by taking the rowwise substitution directly and by
first separating occurrences in the original string. -/
theorem padding_space (x : Tile G) (h : Seamless x) (d : 2 ≤ number (widths E) x) :
    ∃ (K : (paths E).Ends → Type) (t : ∀ w, K w → G w) (y : Tile K)
      (R : Amount K) (f : Subst K (Adjoin K)),
      Names (widths E) x y t ∧ optimal y R ∧ Insertions R f ∧
      Simple (f.act y) ∧ Seamless (f.act y) ∧
      number (widths E) (f.act y) = number (widths E) y ∧
      (∀ n, minimum (widths E) (f.act y) n ↔ minimum (widths E) y n) ∧
      (∀ q, Subword q (f.act y) → q ≠ f.act y → decrease (widths E) y q) ∧
      ∃ (A : PartialOrder (StringOf x)) (B : PartialOrder (StringOf y))
        (D : PartialOrder (StringOf (f.act y))),
        A.le = ColumnRefines ∧ B.le = ColumnRefines ∧ D.le = ColumnRefines ∧
        ∃ (i : StringOf x ≃o StringOf y) (m : StringOf y →o StringOf (f.act y))
          (e : (Subst.rename t).act y = x),
          (∀ b, i.symm b = Along e (replace (Subst.rename t) b)) ∧
          (∀ b, m b = replace f b) ∧
          (∃ c : StringOf (f.act y),
            Steps y (f.act y) ((Weight.all K).count y + 1) m (fun _ => c) ∧
            Steps x (f.act y) ((Weight.all G).count x + 1) (fun a => m (i a)) (fun _ => c)) ∧
          let namedMap := (SSet.toTop.map (CategoryTheory.nerveMap m.toFunctor)).hom
          let originalMap := (SSet.toTop.map
            (CategoryTheory.nerveMap (i.toOrderHom.toFunctor ⋙ m.toFunctor))).hom
          namedMap.Nullhomotopic ∧ originalMap.Nullhomotopic ∧
          ∀ z : SSet.toTop.obj (CategoryTheory.nerve (StringOf x)),
            ∀ l : FundamentalGroup (SSet.toTop.obj (CategoryTheory.nerve (StringOf x))) z,
              FundamentalGroup.map originalMap z l = 1 := by
  sorry

end Wires
end
end Tiling
end WeakUnits.Cells.Plane
end
