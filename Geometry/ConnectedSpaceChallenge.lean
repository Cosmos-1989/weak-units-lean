module
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-! # The punctured presentation category of a free positive term

The free top layer has arbitrary lower strict layers. Its successive string
diagrams use nonempty intervals in every direction. Objects below retain
the entire labelled tree and arrows retain the full positive active map.
-/

namespace WeakUnits
namespace Pasting
/-- An order-preserving map of finite nonempty ordinals [m] → [n]. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k : Nat}
/-- Simplicial operators are determined by their vertex maps. -/
theorem ext {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun i => funext (e i)
  rfl
/-- The identity on a finite ordinal. -/
def ident (m : Nat) : Arrow m m where
  atV i _ := i
  bound _ hi := hi
  mono _ _ _ _ h := h
/-- The composite of two ordinal maps. -/
def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)
/-- Image of the initial vertex. -/
def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
def last (f : Arrow m n) := f.atV m (Nat.le_refl _)
end Arrow
namespace Graph
/-- The unique map to the ordinal [0]. -/
def collapse (m : Nat) : Arrow m 0 where
  atV _ _ := 0
  bound _ _ := Nat.le_refl _
  mono _ _ _ _ _ := Nat.le_refl _
end Graph
end Pasting
end WeakUnits

namespace WeakUnits.Theta
open WeakUnits.Pasting

structure Cat where
  Obj : Type
  hom : Obj → Obj → Type
  unit : ∀ x, hom x x
  mul : ∀ {x y z}, hom x y → hom y z → hom x z
  left : ∀ {x y} (f : hom x y), mul (unit x) f = f
  right : ∀ {x y} (f : hom x y), mul f (unit y) = f
  assoc : ∀ {x y z t} (f : hom x y) (g : hom y z) (h : hom z t),
    mul (mul f g) h = mul f (mul g h)
  pt : Obj
  last : ∀ x, hom x pt
  unique : ∀ {x} (f : hom x pt), f = last x

structure Shape (C : Cat) where
  len : Nat
  slot : Fin len → C.Obj

variable {C : Cat} {m n k : Nat}

def Cross (f : Arrow m n) (i : Fin m) (j : Fin n) : Prop :=
  f.atV i.val (Nat.le_of_lt i.isLt) ≤ j.val ∧ j.val < f.atV (i.val + 1) i.isLt

theorem cross_id {i j : Fin m} (h : Cross (Arrow.ident m) i j) : i = j :=
  Fin.ext (Nat.le_antisymm h.1 (Nat.le_of_lt_succ h.2))

theorem self (i : Fin m) : Cross (Arrow.ident m) i i := ⟨Nat.le_refl _, Nat.lt_succ_self _⟩

theorem same_slot {f : Arrow m n} {i i' : Fin m} {j : Fin n}
    (a : Cross f i j) (b : Cross f i' j) : i = i' := by
  have bound {r s} (h : Cross f r j) (k : Cross f s j) : s.val ≤ r.val := by
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.not_lt_of_ge (Nat.le_trans (f.mono _ _ _ _ lt) k.1) h.2
  exact Fin.ext (Nat.le_antisymm (bound b a) (bound a b))

theorem compose_cross {f : Arrow m n} {g : Arrow n k} {i : Fin m} {j : Fin n} {l : Fin k}
    (a : Cross f i j) (b : Cross g j l) : Cross (f.comp g) i l :=
  ⟨Nat.le_trans (g.mono _ _ _ _ a.1) b.1,
    Nat.lt_of_lt_of_le b.2 (g.mono _ _ _ _ a.2)⟩

theorem slot_exists {g : Arrow n k} (l : Fin k) (p q : Nat)
    (hp : p ≤ n) (hq : q ≤ n) (lo : g.atV p hp ≤ l.val) (hi : l.val < g.atV q hq) :
    ∃ j : Fin n, p ≤ j.val ∧ j.val < q ∧ Cross g j l := by
  induction q with
  | zero =>
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (g.mono _ _ _ _ (Nat.zero_le _)) lo) hi)
  | succ q ih =>
    have hq' := Nat.le_of_lt (show q < n from hq)
    by_cases last : l.val < g.atV q hq'
    · obtain ⟨j,h,k,b⟩ := ih hq' last
      exact ⟨j,h,Nat.lt_succ_of_lt k,b⟩
    have le : p ≤ q := by
      apply Nat.le_of_not_gt
      intro lt
      exact Nat.not_lt_of_ge (Nat.le_trans (g.mono _ _ _ _ lt) lo) hi
    exact ⟨⟨q,hq⟩,le,Nat.lt_succ_self _,Nat.le_of_not_gt last,hi⟩

theorem split_cross {f : Arrow m n} {g : Arrow n k} {i : Fin m} {l : Fin k}
    (h : Cross (f.comp g) i l) : ∃ j, Cross f i j ∧ Cross g j l := by
  obtain ⟨j,a,b,c⟩ := slot_exists (g := g) l _ _ (f.bound _ (Nat.le_of_lt i.isLt))
    (f.bound _ i.isLt) h.1 h.2
  exact ⟨j,⟨a,b⟩,c⟩

structure Hom (X Y : Shape C) where
  outer : Arrow X.len Y.len
  inner : ∀ i j, Cross outer i j → C.hom (X.slot i) (Y.slot j)

variable {X Y Z T : Shape C}

theorem Hom.ext {f g : Hom X Y} (eq : f.outer = g.outer)
    (h : ∀ i j a b, f.inner i j a = g.inner i j b) : f = g := by
  cases f
  cases g
  dsimp at eq h
  subst_vars
  cases funext fun i => funext fun j => funext fun e => h i j e e
  rfl

def unit (X : Shape C) : Hom X X where
  outer := Arrow.ident _
  inner i _ h := (cross_id h) ▸ C.unit (X.slot i)

noncomputable def mul (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  outer := f.outer.comp g.outer
  inner i k h :=
    let j := Classical.choose (split_cross h)
    let pair := Classical.choose_spec (split_cross h)
    C.mul (f.inner i j pair.1) (g.inner j k pair.2)

theorem component (f : Hom X Y) (g : Hom Y Z) (i j k)
    (a : Cross f.outer i j) (b : Cross g.outer j k) (h : Cross (mul f g).outer i k) :
    (mul f g).inner i k h = C.mul (f.inner i j a) (g.inner j k b) := by
  have same (j' : Fin Y.len) (a' : Cross f.outer i j') (b' : Cross g.outer j' k) :
      C.mul (f.inner i j' a') (g.inner j' k b') = C.mul (f.inner i j a) (g.inner j k b) := by
    obtain rfl := same_slot b' b
    rfl
  exact same _ (Classical.choose_spec (split_cross h)).1 (Classical.choose_spec (split_cross h)).2

theorem left (f : Hom X Y) : mul (unit X) f = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact (component _ _ i i j (self i) b a).trans (C.left _)

theorem right (f : Hom X Y) : mul f (unit Y) = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact (component _ _ i j j b (self j) a).trans (C.right _)

theorem assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z T) :
    mul (mul f g) h = mul f (mul g h) := by
  refine Hom.ext rfl ?_
  intro i l a b
  obtain ⟨k,fgi,hk⟩ := split_cross (f := f.outer.comp g.outer) (g := h.outer) a
  obtain ⟨j,fi,gj⟩ := split_cross fgi
  erw [component _ _ _ _ _ fgi hk, component _ _ _ _ _ fi gj,
    component f (mul g h) _ _ _ fi (compose_cross gj hk), component g h _ _ _ gj hk]
  exact C.assoc _ _ _

def horizontal (C : Cat) (m : Nat) : Shape C := ⟨m,fun _ => C.pt⟩

/-- The unique lift of an arbitrary outer map to a horizontal shape. -/
def lift (X : Shape C) (f : Arrow X.len m) : Hom X (horizontal C m) :=
  ⟨f,fun i _ _ => C.last (X.slot i)⟩

theorem lift_unique (f : Hom X (horizontal C m)) : f = lift X f.outer :=
  Hom.ext rfl (fun _ _ a _ => C.unique (f.inner _ _ a))

theorem horizontal_ext {f g : Hom X (horizontal C m)} (h : f.outer = g.outer) : f = g :=
  (lift_unique f).trans ((congrArg (lift X) h).trans (lift_unique g).symm)

noncomputable def wreath (C : Cat) : Cat where
  Obj := Shape C
  hom := Hom
  unit := unit
  mul := mul
  left := left
  right := right
  assoc := assoc
  pt := horizontal C 0
  last X := lift X (Graph.collapse _)
  unique := by
    intro X f
    apply horizontal_ext
    apply Arrow.ext
    intro i h
    exact Nat.eq_zero_of_le_zero (f.outer.bound i h)

def base : Cat where
  Obj := Unit
  hom _ _ := Unit
  unit _ := ()
  mul _ _ := ()
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  pt := ()
  last _ := ()
  unique _ := rfl

noncomputable def theta : Nat → Cat
  | 0 => base
  | n+1 => wreath (theta n)
end WeakUnits.Theta

namespace WeakUnits.Theta.Collapse.Wreath
variable {C : Cat}
def susp (x : C.Obj) : Shape C := ⟨1,fun _ => x⟩
end WeakUnits.Theta.Collapse.Wreath

namespace WeakUnits.Theta
namespace Positive
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

def Increasing (f : Arrow m n) :=
  ∀ i j hi hj, i < j → f.atV i hi < f.atV j hj

namespace Increasing

theorem ident (m) : Increasing (Arrow.ident m) := fun _ _ _ _ h => h

theorem comp {f : Arrow m n} {g : Arrow n k} (p : Increasing f) (q : Increasing g) :
    Increasing (f.comp g) := fun _ _ _ _ h => q _ _ _ _ (p _ _ _ _ h)

theorem step {f : Arrow m n} (h : Increasing f) (i : Fin m) :
    f.atV i.val (Nat.le_of_lt i.isLt) < f.atV (i.val+1) i.isLt :=
  h _ _ _ _ (Nat.lt_succ_self _)
end Increasing
/-- A wide subcategory, specified without imposing a terminal-object
condition on the restricted category. -/
structure Wide (C : Cat) where
  has : ∀ {x y}, C.hom x y → Prop
  unit : ∀ x, has (C.unit x)
  comp : ∀ {x y z} {f : C.hom x y} {g : C.hom y z}, has f → has g → has (C.mul f g)

def Wide.all (C : Cat) : Wide C := ⟨fun _ => True,fun _ => trivial,fun _ _ => trivial⟩

def Wide.step (W : Wide C) : Wide (wreath C) where
  has f := Increasing (Hom.outer f) ∧ ∀ i j h, W.has (Hom.inner f i j h)
  unit X := by
    refine ⟨Increasing.ident _,?_⟩
    intro i j h
    obtain rfl := cross_id h
    exact W.unit _
  comp := by
    intro X Y Z f g u v
    refine ⟨u.1.comp v.1,?_⟩
    intro i j h
    obtain ⟨b,s,t⟩ := split_cross (f := Hom.outer f) (g := Hom.outer g) h
    erw [component f g i b j s t h]
    exact W.comp (u.2 _ _ _) (v.2 _ _ _)

noncomputable def site : (n : Nat) → Wide (theta n) :=
  Nat.rec (motive := fun j => Wide (theta j)) (Wide.all _) (fun _ W => W.step)

namespace Rect
/-- A leaf of a wreath tree gives a maximal generator. Vertices are maximal
only at a node with no columns. -/
noncomputable def maximal : (n : Nat) → (theta n).Obj → Nat → Prop
  | 0, _, d => d = 0
  | n+1, t, d => (Shape.len t = 0 ∧ d = 0) ∨
      ∃ i d', maximal n (Shape.slot t i) d' ∧ d = d'+1

def Pure (n) (t : (theta n).Obj) := ∃ d, ∀ e, maximal n t e → e = d
end Rect
end Positive
def Tall : ∀ n, (theta n).Obj → Prop
  | 0, _ => True
  | n+1, x => ∃ i, Tall n (Shape.slot x i)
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

namespace WeakUnits.Cells
open WeakUnits.Fibres

universe u
variable {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}

/-- A map on boundaries preserving their products in every direction. -/
structure FaceMap (S : Signature B d directions) (T : Signature C d directions) where
  map : B → C
  joint : ∀ {i a b c}, S.P i a b c → T.P i (map a) (map b) (map c)

namespace FaceMap
variable (f : FaceMap S T)

def ident (S : Signature B d directions) : FaceMap S S := ⟨id, fun h => h⟩

def pull (Y : Layer T) : Layer S where
  X a := Y.X (f.map a)
  op p := Y.op (f.joint p)
  laws := by
    constructor
    · intro _ _ _ _ _ _ _ p q r s
      exact Y.laws.1 (f.joint p) (f.joint q) (f.joint r) (f.joint s)
    · intro _ _ _ _ _ _ _ _ _ _ _ ij p q r s t u
      exact Y.laws.2 ij (f.joint p) (f.joint q) (f.joint r)
        (f.joint s) (f.joint t) (f.joint u)
end FaceMap
/-- A map over the fixed lower skeleton. -/
def Preserves (Y Z : Layer S) (f : ∀ a, Y.X a → Z.X a) : Prop :=
  ∀ {i a b c} (p : S.P i a b c) (x : Y.X a) (y : Y.X b),
    f c (Y.op p x y) = Z.op p (f a x) (f b y)
/-- Product preserving map in a single dimension. -/
structure Step (f : FaceMap S T) (X : Layer S) (Y : Layer T) where
  val : ∀ a, X.X a → Y.X (f.map a)
  mult : Preserves X (f.pull Y) val
namespace Step
def ident (X : Layer S) : Step (FaceMap.ident S) X X := ⟨fun _ => id,fun _ _ _ => rfl⟩
end Step
end WeakUnits.Cells

namespace WeakUnits.Cells.Native
variable {B C : Type} {d directions : Nat} {S : Signature B d directions}
    {i : Fin directions} {a b c : B} {A : Layer S}
abbrev bd (u v : A.X a) : A.Ends := ⟨a,u,v⟩

abbrev low (p : S.P i a b c) (r s : A.X a) (t u : A.X b) :
    A.next.P i (bd r s) (bd t u) (bd (A.op p r t) (A.op p s u)) :=
  Layer.Join.low p r s t u

abbrev high (h : d < directions) (p q r : A.X a) :
    A.next.P ⟨d,h⟩ (bd p q) (bd q r) (bd p r) :=
  Layer.Join.top (A := A) (i := ⟨d,h⟩) rfl p q r
end WeakUnits.Cells.Native

namespace WeakUnits.Cells
open Theta Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

theorem assoc_heq (A : Layer S) {l e g r : B}
    (p : S.P i a b l) (q : S.P i l c e) (u : S.P i b c g) (v : S.P i a g r)
    (x : A.X a) (y : A.X b) (z : A.X c) :
    HEq (A.op q (A.op p x y) z) (A.op v x (A.op u y z)) := by
  obtain ⟨k,st,ts⟩ := S.triple p u
  cases S.unique st q
  cases S.unique ts v
  exact heq_of_eq (A.laws.1 p q u v x y z)

theorem rect_heq (A : Layer S) {l e g r h m t : B} (ij : i < j)
    (ab : S.P j a b e) (cl : S.P j c l g) (eg : S.P i e g m)
    (ac : S.P i a c r) (bl : S.P i b l h) (rh : S.P j r h t)
    (x : A.X a) (y : A.X b) (z : A.X c) (w : A.X l) :
    HEq (A.op eg (A.op ab x y) (A.op cl z w)) (A.op rh (A.op ac x z) (A.op bl y w)) := by
  obtain ⟨k,st,ts⟩ := S.rect ij ab cl ac bl
  cases S.unique st eg
  cases S.unique ts rh
  exact heq_of_eq (A.laws.2 ij ab cl eg ac bl rh x y z w)

/-- A family of nerves on the positive site with strictly commuting products. -/
structure System (S : Signature B d directions) (W : Wide J) where
  atShape : J.Obj → Layer S
  pull : ∀ {x y} (g : J.hom x y), W.has g → Step (FaceMap.ident S) (atShape y) (atShape x)
  unit : ∀ {x a} (v : (atShape x).X a), (pull _ (W.unit x)).val a v = v
  comp : ∀ {x y z a} (g : J.hom x y) (h : J.hom y z) (p : W.has g) (q : W.has h)
    (v : (atShape z).X a), (pull g p).val a ((pull h q).val a v) =
      (pull (J.mul g h) (W.comp p q)).val a v

def constant (A : Layer S) (W : Wide J) : System S W :=
  ⟨fun _ => A,fun _ _ => Step.ident _,fun _ => rfl,fun _ _ _ _ _ => rfl⟩

variable {N : System A.next W} {M : System A'.next W} {h : d < directions}

/-- Point labels and one diagram in the prescribed hom for each column.
No empty composite is specified. -/
structure String (N : System A.next W) (a : B) (X : Shape J) where
  node : ∀ k, k ≤ X.len → A.X a
  cell : ∀ j : Fin X.len, (N.atShape (X.slot j)).X
    (bd (node j.val (Nat.le_of_lt j.isLt)) (node (j.val+1) j.isLt))

namespace String

theorem ext {r s : String N a X} (p : ∀ k hk, r.node k hk = s.node k hk)
    (q : ∀ j, HEq (r.cell j) (s.cell j)) : r = s := by
  have u := funext fun k => funext (p k)
  cases r
  cases s
  dsimp only at u q
  cases u
  cases funext fun j => eq_of_heq (q j)
  rfl

def mul (p : S.P i a b c) (r : String N a X) (s : String N b X) : String N c X where
  node k hk := A.op p (r.node k hk) (s.node k hk)
  cell j := (N.atShape _).op (low p _ _ _ _) (r.cell j) (s.cell j)

def layer (N : System A.next W) (X : Shape J) : Layer S where
  X a := String N a X
  op := mul
  laws := by
    constructor
    · intro i a b c l g r p q u v x y z
      apply ext (fun k hk => A.laws.1 p q u v (x.node k hk) (y.node k hk) (z.node k hk))
      exact fun j => assoc_heq (N.atShape (X.slot j)) (low p _ _ _ _) (low q _ _ _ _)
        (low u _ _ _ _) (low v _ _ _ _) (x.cell j) (y.cell j) (z.cell j)
    · intro i j a b c d e f g h k ij ab cd ef ac bd gh x y z w
      apply ext (fun k hk => A.laws.2 ij ab cd ef ac bd gh
        (x.node k hk) (y.node k hk) (z.node k hk) (w.node k hk))
      exact fun v => rect_heq (N.atShape (X.slot v)) ij (low ab _ _ _ _) (low cd _ _ _ _)
        (low ef _ _ _ _) (low ac _ _ _ _) (low bd _ _ _ _) (low gh _ _ _ _)
        (x.cell v) (y.cell v) (z.cell v) (w.cell v)

/-! ## Restriction along a positive map
In each output column the selected input interval is nonempty.
Read its columns from left to right, using only the given strict products. -/
variable {l m u : Nat}

def Pick (W : Wide J) (X : Shape J) (x : J.Obj) (l u : Nat) :=
  ∀ k : Fin X.len, l ≤ k.val → k.val < u → {p : J.hom x (X.slot k) // W.has p}

def Pick.clip (e : Pick W X x l u) {l' u' : Nat} (p : l ≤ l') (q : u' ≤ u) :
    Pick W X x l' u' :=
  fun k a b => e k (Nat.le_trans p a) (Nat.lt_of_lt_of_le b q)

variable (r : String N a X) (h : d < directions)

def entry (k : Fin X.len) (f : {p : J.hom x (X.slot k) // W.has p}) :=
  (N.pull f.val f.property).val _ (r.cell k)

def read (l : Nat) : ∀ (u : Nat) (v : l < u) (w : u ≤ X.len), Pick W X x l u →
    (N.atShape x).X (bd (r.node l (Nat.le_trans (Nat.le_of_lt v) w)) (r.node u w))
  | 0,v,_,_ => (Nat.not_lt_zero _ v).elim
  | u+1,v,w,e =>
    if t : l < u then
      (N.atShape x).op (high h _ _ _)
        (read l u t (Nat.le_of_lt w) (e.clip (Nat.le_refl _) (Nat.le_succ _)))
        (r.entry ⟨u,w⟩ (e _ (Nat.le_of_lt t) (Nat.lt_succ_self _)))
    else by
      have z := Nat.le_antisymm (Nat.le_of_lt_succ v) (Nat.le_of_not_gt t)
      subst u
      exact r.entry ⟨l,w⟩ (e _ (Nat.le_refl _) (Nat.lt_succ_self _))

def picked (g : Theta.Hom X Y) (p : W.step.has g) (j : Fin X.len) :
    Pick W Y (X.slot j) (g.outer.atV j.val (Nat.le_of_lt j.isLt))
      (g.outer.atV (j.val+1) j.isLt) :=
  fun k e u => ⟨g.inner j k ⟨e,u⟩,p.2 _ _ _⟩

variable (h : d < directions)
def along (g : Theta.Hom X Y) (p : W.step.has g) (r : String N a Y) : String N a X where
  node k hk := r.node _ (g.outer.bound k hk)
  cell j := r.read h _ _ (p.1.step j) (g.outer.bound _ j.isLt) (picked g p j)

def bead {b : A.Ends} (v : (N.atShape x).X b) : String N b.wall (susp x) where
  node k _ := match k with
    | 0 => b.src
    | _+1 => b.tgt
  cell j := by
    obtain rfl : j = (0 : Fin 1) := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    exact v
end String
end Native
end
end WeakUnits.Cells

namespace WeakUnits.Geometry.ConnectedTest
open CategoryTheory
open Theta Theta.Positive Theta.Positive.Rect
open Cells Cells.Native
noncomputable section
variable {n d : Nat} {B I : Type} {S : Signature B d}

/-- Endpoint preservation is required at every crossed slot. -/
def active : ∀ n, ∀ {x y : (theta n).Obj}, (theta n).hom x y → Prop
  | 0, _, _, _ => True
  | n+1, _, y, f =>
    ((Theta.Hom.outer f).first = 0 ∧ (Theta.Hom.outer f).last = Shape.len y) ∧
      ∀ i j h, active n (Theta.Hom.inner f i j h)

/-- A globe has at most one slot at each level. -/
def globe : ∀ n, (theta n).Obj → Prop :=
  Nat.rec (motive := fun n => (theta n).Obj → Prop) (fun _ => True)
    (fun _ prev x => Nat.le (Shape.len x) (Nat.succ Nat.zero) ∧ ∀ i, prev (Shape.slot x i))

/-- The labels on the top globe include the named generators. -/
structure Frame (S : Signature B d) (n : Nat) (I : Type) where
  labels : Native.System S (site n)
  disk : (theta n).Obj
  name : I → Sigma (labels.atShape disk).X

def start (S : Signature B d) (G : B → Type) : Frame S 0 (Sigma G) where
  labels := Native.constant (free S G) (site 0)
  disk := ()
  name i := ⟨i.1,includeGen S i.2⟩

/-- One nerve step. The product and restriction on each shape are fixed,
and a generator becomes the corresponding one-column diagram. -/
def builds {A : Layer S} (h : d < 4) (N : Frame A.next n I) (M : Frame S (n+1) I) : Prop :=
  M.disk = Theta.Collapse.Wreath.susp N.disk ∧
  (∀ X : Shape (theta n), M.labels.atShape X = Native.String.layer N.labels X) ∧
  (∀ {X Y : Shape (theta n)} (g : Theta.Hom X Y) (q : (site (n+1)).has g) (a : B),
    HEq ((M.labels.pull g q).val a) (Native.String.along (N := N.labels) (a := a) h g q)) ∧
  ∀ i, HEq (M.name i) (Sigma.mk (β := (Native.String.layer N.labels
    (Theta.Collapse.Wreath.susp N.disk)).X) (N.name i).1.wall
      (Native.String.bead (N := N.labels) (N.name i).2))

/-- The specified nerve step is unique, including its restrictions and generator names. -/
def stage {A : Layer S} (h : d < 4) (N : Frame A.next n I) (M : Frame S (n+1) I) : Prop :=
  builds (A := A) h N M ∧ ∀ M', builds (A := A) h N M' → M' = M

variable (M : Frame Cells.initial.{0} n I)
abbrev Word := (M.labels.atShape M.disk).X PUnit.unit

/-- A pure tree of full height, excluding the globe, with prescribed total
composite along the active principal arrow. -/
structure View (p : Word M) where
  shape : (theta n).Obj
  pure : Pure n shape
  tall : Tall n shape
  puncture : ¬ globe n shape
  label : (M.labels.atShape shape).X PUnit.unit
  total : ∀ f : (theta n).hom M.disk shape, ∀ q : (site n).has f,
    active n f → (M.labels.pull f q).val PUnit.unit label = p

/-- Every positive active refinement over the labels is an arrow. -/
def Refines {p : Word M} (u v : View M p) :=
  { f : (theta n).hom u.shape v.shape // active n f ∧
    ∃ q : (site n).has f, (M.labels.pull f q).val PUnit.unit v.label = u.label }

/-- Presentations are indexed bijectively on objects and on every hom set,
with identities and composition given by the actual wreath operators. -/
def connected : Prop :=
  ∀ p : Word M, (¬ ∃ i, (M.name i).2 = p) →
    ∃ (C : Type) (_ : SmallCategory C) (e : View M p ≃ C)
      (a : ∀ u v : View M p, (e u ⟶ e v) ≃ Refines M u v),
      (∀ u, (a u u (𝟙 (e u))).val = (theta n).unit u.shape) ∧
      (∀ u v w (f : e u ⟶ e v) (g : e v ⟶ e w),
        (a u w (f ≫ g)).val = (theta n).mul (a u v f).val (a v w g).val) ∧
      PathConnectedSpace (SSet.toTop.obj (CategoryTheory.nerve C)) ∧
      (n = 1 → ContractibleSpace (SSet.toTop.obj (CategoryTheory.nerve C)))

/-- Lemma 9.1. No choice of a binary expression or common refinement is assumed. -/
theorem connected_space :
    (∀ {O : Type} (E : (objects O).Ends → Type),
      ∃ A : Frame Cells.initial.{0} 1 (Sigma E),
        stage (A := objects O) (by decide) (start (objects O).next E) A ∧ connected A) ∧
    (∀ {O : Type} {U : Layer (objects O).next} (G : U.Ends → Type),
      ∃ (A : Frame (objects O).next 1 (Sigma G)) (B : Frame Cells.initial.{0} 2 (Sigma G)),
        stage (A := U) (by decide) (start U.next G) A ∧
        stage (A := objects O) (by decide) A B ∧ connected B) ∧
    ∀ {O : Type} {U : Layer (objects O).next} {V : Layer U.next} (G : V.Ends → Type),
      ∃ (A : Frame U.next 1 (Sigma G)) (B : Frame (objects O).next 2 (Sigma G))
        (C : Frame Cells.initial.{0} 3 (Sigma G)),
        stage (A := V) (by decide) (start V.next G) A ∧
        stage (A := U) (by decide) A B ∧
        stage (A := objects O) (by decide) B C ∧ connected C := by
  sorry

end
end WeakUnits.Geometry.ConnectedTest
