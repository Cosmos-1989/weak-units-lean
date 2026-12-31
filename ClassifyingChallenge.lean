module
public import Std

@[expose] public section

/-!
# Section 13. Testing a large comparison on small families of simplices
The source homotopies may vary with the family. The homotopy on the target
is global. The conclusions concern an actual square of fibrant replacements,
maps into arbitrary vertically fibrant targets and the resulting map between
any two reflections satisfying the four displayed mapping tests.
-/

namespace WeakUnits.Tamsamani
universe u v w

/-- A monotone map of nonempty finite ordinals. -/
structure Delta (k l : Nat) where
  app : Fin (k+1) → Fin (l+1)
  mono : ∀ i j, i ≤ j → app i ≤ app j

namespace Delta
variable {k l m : Nat}

/-- The identity ordinal map. -/ def ident (k : Nat) : Delta k k := ⟨id, fun _ _ h => h⟩
/-- Composition of monotone maps in execution order. -/ def comp (f : Delta k l) (g : Delta l m) : Delta k m :=
  ⟨fun i => g.app (f.app i), fun i j h => g.mono _ _ (f.mono i j h)⟩
/-- Select a vertex of [k]. -/ def point (i : Fin (k+1)) : Delta 0 k := ⟨fun _ => i, fun _ _ _ => Fin.le_refl i⟩
/-- The unique projection to [0]. -/ def drop (k : Nat) : Delta k 0 := ⟨fun _ => 0, fun _ _ _ => Fin.le_refl _⟩
end Delta

/-- The first coordinate is outermost. -/
def Shape : Nat → Type
  | 0 => Unit
  | n+1 => Nat × Shape n

/-- The all-zero shape. -/ def zero : (n : Nat) → Shape n
  | 0 => ()
  | n+1 => (0, zero n)

/-- The horizontal maps of a rectangular multisimplex. -/
def Op : {n : Nat} → Shape n → Shape n → Type
  | 0, _, _ => Unit
  | n+1, p, q => Delta p.1 q.1 × Op (n := n) p.2 q.2

namespace Op

/-- Identity on a tuple of ordinals. -/ def ident : {n : Nat} → (p : Shape n) → Op p p
  | 0, _ => ()
  | n+1, p => (Delta.ident p.1, ident (n := n) p.2)

/-- Coordinatewise composition of ordinal maps. -/ def comp : {n : Nat} → {p q r : Shape n} → Op p q → Op q r → Op p r
  | 0, _, _, _, _, _ => ()
  | n+1, _, _, _, f, g => (f.1.comp g.1, comp (n := n) f.2 g.2)

variable {n : Nat} {p q r : Shape n}

/-- Precomposition by the identity leaves a multi-index map unchanged. -/
@[simp] theorem id_comp (f : Op p q) : comp (ident p) f = f := by
  induction n with
  | zero => cases f; rfl
  | succ n ih => exact Prod.ext rfl (ih f.2)

/-- Postcomposition by the identity leaves a multi-index map unchanged. -/
@[simp] theorem comp_id (f : Op p q) : comp f (ident q) = f := by
  induction n with
  | zero => cases f; rfl
  | succ n ih => exact Prod.ext rfl (ih f.2)
/-- Composition of multi-index operators is associative. -/
theorem assoc {s : Shape n} (a : Op p q) (b : Op q r) (c : Op r s) :
    comp (comp a b) c = comp a (comp b c) := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih a.2 b.2 c.2)
end Op

/-- Strictly functorial multisimplicial space. -/
structure Space (n : Nat) where
  pt : Shape n → Nat → Type u
  res : ∀ {p q k l}, Op p q → Delta k l → pt q l → pt p k
  ident : ∀ {p k} (x : pt p k), res (Op.ident p) (Delta.ident k) x = x
  comp : ∀ {p q r k l m} (a : Op p q) (b : Op q r) (s : Delta k l) (t : Delta l m)
    (x : pt r m), res a s (res b t x) = res (Op.comp a b) (s.comp t) x

variable {n : Nat} {X : Space.{u} n} {Y : Space.{v} n} {Z : Space.{w} n}

/-- Naturality with respect to every horizontal and vertical operator. -/
structure Hom (X : Space.{u} n) (Y : Space.{v} n) where
  app : ∀ {p k}, X.pt p k → Y.pt p k
  nat : ∀ {p q k l} (a : Op p q) (s : Delta k l) (x : X.pt q l),
    app (X.res a s x) = Y.res a s (app x)

namespace Hom

/-- The identity map of a multisimplicial space. -/ def id (X : Space n) : Hom X X := ⟨fun x => x,fun _ _ _ => rfl⟩
/-- Compose maps at every index. -/ def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨fun x => g.app (f.app x),fun a s x => by rw [f.nat,g.nat]⟩

/-- Maps agreeing on every simplex at each shape are equal. -/
theorem ext {f g : Hom X Y} (e : ∀ {p k} (x : X.pt p k), f.app x = g.app x) :
    f = g := by
  cases f; cases g
  have h := funext fun p => funext fun k => funext (@e p k)
  cases h; rfl

end Hom
namespace Transfer

variable {n m r j k l : Nat} {p q : Shape n} {B X Y : Space.{u} n}

/-- A subpresheaf specified as a stable predicate in all directions. -/
structure Part (B : Space n) where
  has : ∀ {p k}, B.pt p k → Prop
  stable : ∀ {p q k l} (b : Op p q) (s : Delta k l) {x : B.pt q l},
    has x → has (B.res b s x)

/-- The subspace whose simplices satisfy the predicate. -/ def Part.obj (A : Part B) : Space n where
  pt p k := {x : B.pt p k // A.has x}
  res b s x := ⟨_,A.stable b s x.property⟩
  ident x := Subtype.ext (B.ident x.val)
  comp b c s t x := Subtype.ext (B.comp b c s t x.val)
/-- Product with the standard simplicial interval. -/ def cylinder (B : Space n) : Space n where
  pt p k := Delta k 1 × B.pt p k
  res b s x := (s.comp x.1,B.res b s x.2)
  ident x := Prod.ext rfl (B.ident x.2)
  comp b c s t x := Prod.ext rfl (B.comp b c s t x.2)
end Transfer
end WeakUnits.Tamsamani
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}

/-- Both the indexing presheaf and each generating inclusion are small.
    The classifying diagrams themselves live one universe up. -/
structure Test (n : Nat) where
  space : Space.{0} n
  face : Part space

/-- The inclusion of the indicated subspace. -/ def incl {B : Space.{u} n} (A : Part B) : Hom A.obj B :=
  ⟨fun x => x.val,fun _ _ _ => rfl⟩
/-- The constant simplex at the selected endpoint. -/
abbrev atTime (i : Fin 2) (k : Nat) : Delta k 1 := (Delta.drop k).comp (Delta.point i)

/-- Inclusion into the chosen end of a cylinder. -/ def atEnd (i : Fin 2) (X : Space.{u} n) : Hom X (cylinder X) :=
  ⟨fun x => (atTime i _,x),fun _ _ _ => rfl⟩
/-- The cylinder on a subspace together with one entire end. -/
def tube {X : Space.{u} n} (A : Part X) (i : Fin 2) : Part (cylinder X) where
  has {p k} t := A.has t.2 ∨ t.1 = atTime i k
  stable := by
    rintro p q k l b s ⟨t,x⟩ h
    change A.has x ∨ t = atTime i l at h
    rcases h with h|rfl
    · exact .inl (A.stable b s h)
    exact .inr rfl

/-- A cylinder extension test on a small multisimplicial space. -/ def Cylinder (t : Test n) : Prop :=
  ∃ (B : Space.{0} n) (A : Part B) (i : Fin 2), t = ⟨cylinder B,tube A i⟩

/-- Every square against the indicated inclusion admits a diagonal. -/
def Lift {B : Space.{u} n} (A : Part B) {X : Space.{v} n} {Y : Space.{w} n}
    (f : Hom X Y) : Prop :=
  ∀ (a : Hom A.obj X) (b : Hom B Y), a.comp f = (incl A).comp b →
    ∃ g : Hom B X, (incl A).comp g = a ∧ g.comp f = b

/-- The right lifting property against the specified family of tests. -/
def Right (G : Test n → Prop) {X : Space.{v} n} {Y : Space.{w} n} (f : Hom X Y) :=
  ∀ t, G t → Lift t.face f

/-- A fibration defined by lifting against the small cylinder tests. -/
def FibreMap {X : Space.{v} n} {Y : Space.{w} n} (f : Hom X Y) : Prop :=
  Right Cylinder f

/-- The one-point space in every degree. -/ def terminal (n : Nat) : Space.{1} n where
  pt _ _ := PUnit
  res _ _ _ := PUnit.unit
  ident _ := rfl
  comp _ _ _ _ _ := rfl

/-- The map to the terminal object. -/ def endMap (X : Space.{u} n) : Hom X (terminal n) :=
  ⟨fun _ => PUnit.unit,fun _ _ _ => rfl⟩

/-- The map to the point satisfies the cylinder lifting condition. -/
def Fibrant (X : Space.{u} n) := FibreMap (endMap X)
namespace Tree
variable {U : Space.{u} n} {V : Space.{v} n}
/-- All squares with the given left and right sides have fillers. -/
def Orthogonal {B : Space.{w} n} {D : Space.{z} n} (j : Hom B D) (g : Hom U V) :=
  ∀ (a : Hom B U) (b : Hom D V), a.comp g = j.comp b →
    ∃ h : Hom D U, j.comp h = a ∧ h.comp g = b
end Tree
/-- A small family of simplices, with no restriction on their dimensions. -/
structure Family (X : Space.{1} n) where
  I : Type
  shape : I → Shape n
  degree : I → Nat
  val : ∀ i, X.pt (shape i) (degree i)

namespace Family

/-- Every member of the family belongs to the indicated subspace. -/
def In (d : Family X) (S : Part X) : Prop := ∀ i, S.has (d.val i)
end Family
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}

/-- Cartesian product in every degree. -/ def prod (A : Space.{u} n) (B : Space.{v} n) : Space.{max u v} n where
  pt p k := A.pt p k × B.pt p k
  res b s x := (A.res b s x.1,B.res b s x.2)
  ident _ := Prod.ext (A.ident _) (B.ident _)
  comp a b s t _ := Prod.ext (A.comp a b s t _) (B.comp a b s t _)

/-- The product of two diagram maps. -/ def prodMap (f : Hom A B) (g : Hom C D) : Hom (prod A C) (prod B D) where
  app x := (f.app x.1,g.app x.2)
  nat b s _ := Prod.ext (f.nat b s _) (g.nat b s _)

/-- The representable at the indicated shape and simplicial degree. -/
def simplex (p : Shape n) (k : Nat) : Space.{0} n where
  pt q l := Op q p × Delta l k
  res b s x := (Op.comp b x.1,s.comp x.2)
  ident _ := Prod.ext (Op.id_comp _) rfl
  comp _ _ _ _ _ := Prod.ext (Op.assoc _ _ _).symm rfl

/-- The map of representables induced by the chosen operators. -/
def move (a : Op p q) (s : Delta k l) : Hom (simplex p k) (simplex q l) where
  app x := (Op.comp x.1 a,x.2.comp s)
  nat b _ x := Prod.ext (Op.assoc b x.1 a) rfl

/-- The internal hom with simplices given by maps parametrized by representables. -/
def power (A : Space.{u} n) (B : Space.{v} n) : Space.{max u v} n where
  pt p k := Hom (prod A (simplex p k)) B
  res a s f := (prodMap (Hom.id A) (move a s)).comp f
  ident f := Hom.ext fun _ => congrArg f.app (Prod.ext rfl (Prod.ext (Op.comp_id _) rfl))
  comp _ _ _ _ f := Hom.ext fun _ => congrArg f.app
    (Prod.ext rfl (Prod.ext (Op.assoc _ _ _) rfl))

/-- Precomposition on internal homs. -/ def pre (f : Hom A B) (C : Space.{w} n) : Hom (power B C) (power A C) where
  app g := (prodMap f (Hom.id _)).comp g
  nat _ _ _ := rfl
/-- Anodyne maps in the vertical simplicial direction are specified
    by their left lifting property. -/
def Anodyne (i : Hom A B) : Prop :=
  ∀ {X Y : Space.{1} n} {f : Hom X Y}, FibreMap f → Tree.Orthogonal i f
/-- Evaluate a map from a cylinder at an endpoint. -/
def evaluate (h : Hom (cylinder A) B) (i : Fin 2) : Hom A B := (atEnd i A).comp h

/-- Equivalence generated by cylinder homotopies. -/ inductive Homotopic : Hom A B → Hom A B → Prop where
  | edge (h : Hom (cylinder A) B) : Homotopic (evaluate h 0) (evaluate h 1)
  | refl (f) : Homotopic f f
  | symm {f g} : Homotopic f g → Homotopic g f
  | trans {f g h} : Homotopic f g → Homotopic g h → Homotopic f h
/-- On some subspace containing any prescribed small family, the two restrictions are homotopic. -/
def Local {X : Space.{1} n} (f g : Hom X B) : Prop :=
  ∀ d : Family X, ∃ S : Part X, d.In S ∧ Homotopic ((incl S).comp f) ((incl S).comp g)
/-- A two-sided inverse up to homotopy exists. -/ def Invertible (f : Hom A B) :=
  ∃ s : Hom B A, Homotopic (Hom.id A) (f.comp s) ∧ Homotopic (Hom.id B) (s.comp f)
/-- Evaluate at the all-zero shape while retaining the simplicial parameter. -/
def atZero (A : Space.{u} n) : Space.{u} 0 where
  pt _ k := A.pt (zero n) k
  res _ s t := A.res (Op.ident _) s t
  ident x := A.ident x
  comp _ _ s t x := by
    have d := A.comp (Op.ident (zero n)) (Op.ident _) s t x
    rw [Op.id_comp] at d
    exact d

/-- The induced map on values at the all-zero shape. -/ def zeroMap (f : Hom A B) : Hom (atZero A) (atZero B) :=
  ⟨fun x => f.app x, fun _ s x => f.nat (Op.ident _) s x⟩
/-- The simplicial mapping space obtained from the internal hom. -/
def MapSpace (A : Space.{u} n) (B : Space.{v} n) : Space.{max u v} 0 :=
  atZero (power A B)

/-- Precompose on the simplicial mapping space. -/ def restrict (f : Hom A B) (C : Space.{w} n) :
    Hom (MapSpace B C) (MapSpace A C) :=
  zeroMap (pre f C)
/-- The right lifting property against every small subobject test. -/
def Trivial {X : Space.{u} n} {Y : Space.{v} n} (f : Hom X Y) := Right (fun _ => True) f
end
noncomputable section
variable {n : Nat}
variable {X Y P Q Z : Space.{1} n} {f : Hom X Y} {g : Hom Y X}
    (l : Local (Hom.id X) (f.comp g)) (r : Homotopic (g.comp f) (Hom.id Y))
include l r
/-- A local source inverse and a global target inverse give a trivial fibration after compatible fibrant replacements. -/
theorem local_square :
    ∃ (A B : Space.{1} n) (j : Hom X A) (i : Hom Y B) (p : Hom A B),
      Fibrant A ∧ Fibrant B ∧ Anodyne j ∧ Anodyne i ∧ Trivial p ∧ j.comp p = f.comp i := by sorry

/-- The same inverse conditions make restriction into a fibrant target a homotopy equivalence. -/
theorem local_mapping (d : Fibrant Z) : Invertible (pre f Z) := by sorry

/-- A comparison between fibrant targets is invertible when both maps pass the two restriction tests and the square commutes up to homotopy. -/
theorem local_reflection (u : Hom X P) (v : Hom Y Q) (m : Hom P Q)
    (a : Fibrant P) (b : Fibrant Q)
    (up : Invertible (restrict u P)) (uq : Invertible (restrict u Q))
    (vp : Invertible (restrict v P)) (vq : Invertible (restrict v Q))
    (e : Homotopic (u.comp m) (f.comp v)) : Invertible m := by sorry
end
end WeakUnits.Rezk.Kan
