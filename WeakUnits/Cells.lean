module
public import WeakUnits.Segal

@[expose] public section

/-!
# Strict globular cells without units

Boundaries at degree d+1 are actual pairs of d-cells over the same
(d−1)-boundary. Products below d compose their two faces separately.
The product at d is defined exactly at a literal common face. Starting
from one empty boundary, this gives the same-dimensional globular
operations in the introduction, without default products on unmatched
cells or chosen units. The number of directions defaults to four for the concrete model.
-/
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

theorem bound {i a b c} (p : A.Join i a b c) : i.val < d+1 := by
  cases p with
  | low p => exact Nat.lt_succ_of_lt (S.below p)
  | top h => exact Nat.lt_succ_of_le (Nat.le_of_eq h)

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

def laws (S : Signature B d directions) (G : B → Type u) (a : B) : Setoid (Term S G a) :=
  ⟨Eqn,⟨.same,.sym,.seq⟩⟩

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

def includeGen (S : Signature B d directions) {a} (x : G a) : (free S G).X a :=
  Quotient.mk (laws S G a) (.gen x)

variable (Y : Layer S) (v : ∀ a, G a → Y.X a)

def eval : ∀ {a}, Term S G a → Y.X a
  | _, .gen x => v _ x
  | _, .mul p x y => Y.op p (eval x) (eval y)

theorem eval_eq {a} {x y : Term S G a} (h : Eqn x y) : eval Y v x = eval Y v y := by
  induction h with
  | same => rfl
  | sym _ ih => exact ih.symm
  | seq _ _ ih jh => exact ih.trans jh
  | cong _ _ _ ih jh => simp only [eval,ih,jh]
  | assoc p q r s => exact Y.laws.1 p q r s _ _ _
  | exchange ij p q r s t u => exact Y.laws.2 ij p q r s t u _ _ _ _

def extension (a) : (free S G).X a → Y.X a :=
  Quotient.lift (eval Y v) (fun _ _ h => eval_eq Y v h)

/-- A map over the fixed lower skeleton. -/
def Preserves (Y Z : Layer S) (f : ∀ a, Y.X a → Z.X a) : Prop :=
  ∀ {i a b c} (p : S.P i a b c) (x : Y.X a) (y : Y.X b),
    f c (Y.op p x y) = Z.op p (f a x) (f b y)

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

/-- All generating labels occur even after taking the quotient. -/
theorem coverage (onto : ∀ a, Function.Surjective (v a)) :
    ∀ a, Function.Surjective (extension Y v a) := by
  intro a y
  obtain ⟨x,h⟩ := onto a y
  exact ⟨includeGen S x,h⟩

end WeakUnits.Cells
