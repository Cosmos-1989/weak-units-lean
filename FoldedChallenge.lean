module
public import Std

@[expose] public section
/-!
# The Tamsamani comparison in every finite dimension

Proposition 15.1. Both relative functors detect weak equivalences.
The four natural transformations are given before localization.
The two relative categories below use the tuple Segal condition
and the injective model on the product of simplex categories.
-/
/-! ## Relative categories and zigzags over a fixed index -/
namespace WeakUnits.Ordinary
universe u v w z

structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : ∀ a, Hom a a
  mul : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  left : ∀ {a b} (f : Hom a b), mul (one a) f = f
  right : ∀ {a b} (f : Hom a b), mul f (one b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    mul (mul f g) h = mul f (mul g h)

structure Fun (C : Category.{u,v}) (D : Category.{w,z}) where
  obj : C.Obj → D.Obj
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  one : ∀ a, map (C.one a) = D.one (obj a)
  mul : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    map (C.mul f g) = D.mul (map f) (map g)
/-- A category with marked arrows. Saturation is unnecessary here. -/
structure Relative extends Category.{u,v} where
  weak : ∀ {a b}, Hom a b → Prop

structure RelFun (C : Relative.{u,v}) (D : Relative.{w,z})
    extends Fun C.toCategory D.toCategory where
  weak : ∀ {a b} (f : C.Hom a b), C.weak f → D.weak (map f)
end WeakUnits.Ordinary
namespace WeakUnits.Ordinary
universe u v w z
variable {C : Relative.{u,v}} {D : Relative.{w,z}}

def RelFun.identity (C : Relative) : RelFun C C where
  obj := id
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ w := w

def RelFun.follow {E : Relative} (F : RelFun C D) (G : RelFun D E) : RelFun C E where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  one x := by rw [F.one,G.one]
  mul f g := by rw [F.mul,G.mul]
  weak f h := G.weak _ (F.weak f h)
end WeakUnits.Ordinary
namespace WeakUnits.Ordinary
universe u v w z
variable {C D E : Relative.{1,0}} {I : Relative.{u,v}}
noncomputable section

/-- A strict natural transformation, objectwise a weak equivalence. -/
structure Change (u v : RelFun I C) where
  val : ∀ x, C.Hom (u.obj x) (v.obj x)
  weak : ∀ x, C.weak (val x)
  natural : ∀ {x y} (f : I.Hom x y), C.mul (u.map f) (val y) = C.mul (val x) (v.map f)
inductive Zigzag : RelFun I C → RelFun I C → Prop
  | step {u v} : Change u v → Zigzag u v
  | refl (u) : Zigzag u u
  | rev {u v} : Zigzag u v → Zigzag v u
  | join {u v w} : Zigzag u v → Zigzag v w → Zigzag u w
end
end WeakUnits.Ordinary
/-! ## The recursive Tamsamani category

The last simplicial variable is discrete by recursion. Hom objects are
strict fibres of the two vertex maps. The comparison on each tuple
uses equivalences in one lower dimension. -/
namespace WeakUnits.Tamsamani
universe u v w
/-- A monotone map from [k] to [l]. -/
structure Delta (k l : Nat) where
  app : Fin (k+1) → Fin (l+1)
  mono : ∀ i j, i ≤ j → app i ≤ app j
namespace Delta
variable {k l m : Nat}
/-- Identity on [k]. -/
def ident (k : Nat) : Delta k k := ⟨id, fun _ _ h => h⟩
/-- Ordinal maps composed in execution order. -/
def comp (f : Delta k l) (g : Delta l m) : Delta k m :=
  ⟨fun i => g.app (f.app i), fun i j h => g.mono _ _ (f.mono i j h)⟩
/-- The ith vertex. -/
def point (i : Fin (k+1)) : Delta 0 k := ⟨fun _ => i, fun _ _ _ => Fin.le_refl i⟩
/-- The unique map to [0]. -/
def drop (k : Nat) : Delta k 0 := ⟨fun _ => 0, fun _ _ _ => Fin.le_refl _⟩

theorem ext {a b : Delta k l} (h : ∀ i, a.app i = b.app i) : a = b := by
  cases a; cases b; cases funext h; rfl
@[simp] theorem comp_id (f : Delta k l) : f.comp (ident l) = f := rfl
@[simp] theorem comp_drop (f : Delta k l) : f.comp (drop l) = drop k := rfl
def edge (i j : Fin (k+1)) (h : i ≤ j) : Delta 1 k where
  app a := if a.val = 0 then i else j
  mono := by
    intro a b e
    split <;> split
    · exact Fin.le_refl _
    · exact h
    · rename_i ha hb; exact False.elim (ha (Nat.eq_zero_of_le_zero (Nat.le_trans e (Nat.le_of_eq hb))))
    · exact Fin.le_refl _
end Delta

/-- A horizontal multidegree, outer coordinate first. -/
def Shape : Nat → Type
  | 0 => Unit
  | n+1 => Nat × Shape n
/-- The all-zero multidegree. -/
def zero : (n : Nat) → Shape n
  | 0 => ()
  | n+1 => (0, zero n)
/-- The horizontal maps of a rectangular multisimplex. -/
def Op : {n : Nat} → Shape n → Shape n → Type
  | 0, _, _ => Unit
  | n+1, p, q => Delta p.1 q.1 × Op (n := n) p.2 q.2

namespace Op
/-- Identity of a multidegree. -/
def ident : {n : Nat} → (p : Shape n) → Op p p
  | 0, _ => ()
  | n+1, p => (Delta.ident p.1, ident (n := n) p.2)
/-- Componentwise horizontal composition. -/
def comp : {n : Nat} → {p q r : Shape n} → Op p q → Op q r → Op p r
  | 0, _, _, _, _, _ => ()
  | n+1, _, _, _, f, g => (f.1.comp g.1, comp (n := n) f.2 g.2)
/-- Unique operator to the all-zero multidegree. -/
def drop : {n : Nat} → (p : Shape n) → Op p (zero n)
  | 0, _ => ()
  | n+1, p => (Delta.drop p.1, drop (n := n) p.2)
variable {n : Nat} {p q r : Shape n}
@[simp] theorem id_comp (f : Op p q) : comp (ident p) f = f := by
  induction n with
  | zero => cases f; rfl
  | succ n ih => exact Prod.ext rfl (ih f.2)
@[simp] theorem comp_id (f : Op p q) : comp f (ident q) = f := by
  induction n with
  | zero => cases f; rfl
  | succ n ih => exact Prod.ext rfl (ih f.2)
@[simp] theorem comp_drop (f : Op p q) : comp f (drop q) = drop p := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih f.2)

/-- The two operators agree down to some horizontal direction in which
the source is [0]. The remaining inner operators may be arbitrary. -/
def Agree : {n : Nat} → {p q : Shape n} → Op p q → Op p q → Prop
  | 0, _, _, _, _ => False
  | n+1, p, _, a, b => a.1 = b.1 ∧ (p.1 = 0 ∨ Agree (n := n) a.2 b.2)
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
/-- Composition of natural transformations in execution order. -/
def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨fun x => g.app (f.app x),fun a s x => by rw [f.nat,g.nat]⟩

/-- All horizontal vertex restrictions, at every depth, are constant
in the directions remaining below the vertex, including space. -/
def Good (X : Space n) {q l} (x : X.pt q l) : Prop :=
  ∀ {p k} (a b : Op p q), Op.Agree a b → ∀ s t : Delta k l,
    X.res a s x = X.res b t x

/-- Every simplex has constant inner directions at horizontal vertices. -/
def Globular (X : Space n) : Prop := ∀ {p k} (x : X.pt p k), Good X x
def Hom.id (X : Space n) : Hom X X := ⟨fun x => x,fun _ _ _ => rfl⟩
end WeakUnits.Tamsamani
namespace WeakUnits.Tamsamani
universe u v
variable {n m k l : Nat} {p q : Shape n}
  {X : Space.{u} (n+1)}
/-- Adjoin an outer simplicial degree. -/
abbrev cons (m : Nat) (p : Shape n) : Shape (n+1) := (m,p)
/-- Adjoin an outer ordinal operator. -/
abbrev join {m r : Nat} (a : Delta m r) (b : Op p q) : Op (cons m p) (cons r q) := (a,b)
/-- Object tuples in the outer direction at inner and vertical degree zero. -/
abbrev Tuple (X : Space (n+1)) (m : Nat) := Fin (m+1) → X.pt (cons 0 (zero n)) 0

/-- All outer vertex restrictions are constant at the prescribed vertices. -/
def Over (X : Space (n+1)) (a : Tuple X m) (x : X.pt (cons m p) k) : Prop :=
  ∀ i, X.res (join (Delta.point i) (Op.ident p)) (Delta.ident k) x =
    X.res (join (Delta.ident 0) (Op.drop p)) (Delta.drop k) (a i)

variable {a : Tuple X m} {x : X.pt (cons m p) k}

theorem Over.restrict (h : Over X a x) (i : Fin (m+1)) (b : Op q p) (s : Delta l k) :
    X.res (join (Delta.point i) b) s x =
      X.res (join (Delta.ident 0) (Op.drop q)) (Delta.drop l) (a i) := by
  have r := congrArg (fun y => X.res (join (Delta.ident 0) b) s y) (h i)
  simp only [X.comp, Delta.comp_id, Delta.comp_drop] at r
  change X.res (join (Delta.point i) (Op.comp b (Op.ident p))) s x =
    X.res (join (Delta.ident 0) (Op.comp b (Op.drop p))) (Delta.drop l) (a i) at r
  rw [Op.comp_id,Op.comp_drop] at r
  exact r

theorem Over.res (h : Over X a x) (b : Op q p) (s : Delta l k) :
    Over X a (X.res (join (Delta.ident m) b) s x) := by
  intro i
  rw [X.comp]
  change X.res (join (Delta.point i) (Op.comp (Op.ident q) b)) s x = _
  rw [Op.id_comp]
  exact h.restrict i b s

/-- The strict fibre of the vertex map at the tuple of constant sections. -/
def fibre (X : Space (n+1)) (a : Tuple X m) : Space n where
  pt p k := {x : X.pt (cons m p) k // Over X a x}
  res b s x := ⟨_,Over.res x.property b s⟩
  ident x := Subtype.ext (X.ident x.val)
  comp b c s t x := Subtype.ext (X.comp (join (Delta.ident m) b)
    (join (Delta.ident m) c) s t x.val)
/-- Evaluation at an outer simplicial degree. -/
def layer (X : Space (n+1)) (m : Nat) : Space n where
  pt p k := X.pt (cons m p) k
  res b s x := X.res (join (Delta.ident m) b) s x
  ident x := X.ident x
  comp b c s t x := X.comp (join (Delta.ident m) b) (join (Delta.ident m) c) s t x
variable {n m r k l : Nat} {p q : Shape n}
  {X : Space.{u} (n+1)} {Y : Space.{v} (n+1)} {a : Tuple X m}

/-- Restrict the outer tuple, then take the corresponding map of inner fibres. -/
def fibreMap (X : Space (n+1)) (a : Tuple X m) (d : Delta r m) :
    Hom (fibre X a) (fibre X (a ∘ d.app)) where
  app := fun {p k} x => ⟨X.res (join d (Op.ident p)) (Delta.ident k) x.val,by
    intro i
    rw [X.comp]
    change X.res (join (Delta.point (d.app i)) (Op.comp (Op.ident p) (Op.ident p)))
      (Delta.ident k) x.val = _
    rw [Op.id_comp]
    exact x.property (d.app i)⟩
  nat := by
    intro p q k l b s x
    apply Subtype.ext
    change X.res (join d (Op.ident p)) (Delta.ident k)
      (X.res (join (Delta.ident m) b) s x.val) =
      X.res (join (Delta.ident r) b) s
        (X.res (join d (Op.ident q)) (Delta.ident l) x.val)
    rw [X.comp,X.comp]
    change X.res (join d (Op.comp (Op.ident p) b)) s x.val =
      X.res (join d (Op.comp b (Op.ident q))) s x.val
    rw [Op.id_comp,Op.comp_id]

def fibreNat (f : Hom X Y) (a : Tuple X m) :
    Hom (fibre X a) (fibre Y (fun i => f.app (a i))) where
  app := fun {p k} x => ⟨f.app x.val,by
    intro i
    rw [← f.nat,← f.nat,x.property i]⟩
  nat b s x := Subtype.ext (f.nat _ _ _)
end WeakUnits.Tamsamani
namespace WeakUnits.Tamsamani
universe u v
variable {n m k : Nat} {p : Shape n} {I : Type v} (A : I → Space.{u} n)

def product : Space n where
  pt q l := ∀ i, (A i).pt q l
  res b s x := fun i => (A i).res b s (x i)
  ident x := funext fun i => (A i).ident (x i)
  comp b c s t x := funext fun i => (A i).comp b c s t (x i)
end WeakUnits.Tamsamani
namespace WeakUnits.Tamsamani
universe u v
variable {n k l : Nat} {p : Shape n}
/-- Restrict only the space coordinate. -/
def vertical (X : Space n) (s : Delta k l) (x : X.pt p l) :=
  X.res (Op.ident p) s x
namespace Transfer
variable {X Y : Space.{u} n}
def Iso (e : Hom X Y) : Prop := ∀ p k,
    Function.Injective (e.app (p := p) (k := k)) ∧
    Function.Surjective (e.app (p := p) (k := k))
variable {n m : Nat} {U : Space.{u} (n+1)}

/-- Restriction to consecutive outer edges of a tuple, in any dimension. -/
def spineEdge (i : Fin m) : Delta 1 m := Delta.edge i.castSucc i.succ (Nat.le_succ i.val)

def edgeFibre (a : Tuple U m) (i : Fin m) := fibre U (a ∘ (spineEdge i).app)

def segalMap (a : Tuple U m) : Hom (fibre U a) (product (edgeFibre a)) where
  app z i := (fibreMap U a (spineEdge i)).app z
  nat b s z := funext fun i => (fibreMap U a (spineEdge i)).nat b s z
end Transfer
end WeakUnits.Tamsamani
namespace WeakUnits.Tamsamani.Recursive
universe u
variable {n : Nat}
/-- Constancy in the last simplicial direction. -/
def IsSet (X : Space n) : Prop :=
  ∀ {p k l} (x : X.pt p k) (s t : Delta l k), vertical X s x = vertical X t x
end WeakUnits.Tamsamani.Recursive
namespace WeakUnits.Tamsamani.Recursive.Essential
open Transfer
universe u v
variable {n m k : Nat} {p : Shape n} {X Y Z A B : Space.{u} n}
    {U V : Space.{u} (n+1)} {I : Type v}

abbrev Obj (X : Space n) := X.pt (zero n) 0
abbrev Cell (U : Space (n+1)) (m : Nat) := U.pt (cons m (zero n)) 0

inductive Closure {T : Type u} (r : T → T → Prop) : T → T → Prop
  | step {x y} : r x y → Closure r x y
  | refl (x) : Closure r x x
  | sym {x y} : Closure r x y → Closure r y x
  | trans {x y z} : Closure r x y → Closure r y z → Closure r x z

def pair (U : Space (n+1)) (x y : Obj U) : Tuple U 1 :=
  fun i => if i.val = 0 then x else y

def Related (R : (X : Space.{u} n) → Obj X → Obj X → Prop)
    (x y : Obj U) (a b : Cell U 1) : Prop :=
  ∃ i j : Obj (fibre U (pair U x y)), i.val = a ∧ j.val = b ∧ R _ i j

def face (d : Delta 1 m) (z : Cell U m) : Cell U 1 :=
  U.res (join d (Op.ident (zero n))) (Delta.ident 0) z

def Step (R : (X : Space.{u} n) → Obj X → Obj X → Prop) (U : Space.{u} (n+1))
    (x y : Obj U) : Prop :=
  ∃ t s : Cell U 2,
    Related R x y (face (spineEdge 0) t) (face (spineEdge 1) s) ∧
    Related R y x (face (spineEdge 1) t) (face (spineEdge 0) s) ∧
    Related R x x (face (Delta.edge 0 2 (by decide)) t) (face (Delta.drop 1) x) ∧
    Related R y y (face (Delta.edge 0 2 (by decide)) s) (face (Delta.drop 1) y)

/-- Equivalence of objects generated by pairs of inverse triangles. -/
def Eqv : {n : Nat} → (X : Space.{u} n) → Obj X → Obj X → Prop
  | 0, _ => Eq
  | n+1, X => Closure (Step (Eqv (n := n)) X)
/-- Recursive full faithfulness, with essential surjectivity at each
positive depth and an invertible map of sets at the base. -/
def DK : {n : Nat} → {X Y : Space.{u} n} → Hom X Y → Prop
  | 0, _, _, f => Iso f
  | n+1, X, Y, f => (∀ y : Obj Y, ∃ x : Obj X, Eqv Y (f.app x) y) ∧
      ∀ a : Tuple X 1, DK (n := n) (fibreNat f a)
/-- The tuple version avoids any choice of inverses to the Segal maps. -/
def Tuples {n : Nat} : Space.{u} n → Prop :=
  Nat.rec (motive := fun k => Space.{u} k → Prop) IsSet
    (fun _ P X => Globular X ∧ (∀ m, P (layer X m)) ∧
      ∀ m (a : Tuple X m), DK (segalMap a)) n

def tupleSets (n : Nat) : Ordinary.Relative.{u+1,u} where
  Obj := {X : Space.{u} n // Tuples X}
  Hom X Y := Hom X.val Y.val
  one X := Hom.id X.val
  mul f g := f.comp g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := DK f
end WeakUnits.Tamsamani.Recursive.Essential
/-! ## Simplicial sets and the cylinder test -/
namespace WeakUnits.Pasting
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k l : Nat}
def ident (m : Nat) : Arrow m m where
  atV i _ := i
  bound _ hi := hi
  mono _ _ _ _ h := h
def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)
end Arrow
structure Simp where
  obj : Nat → Type
  act : ∀ {k m}, Arrow k m → obj m → obj k
  ident : ∀ {m} (x : obj m), act (Arrow.ident m) x = x
  comp : ∀ {k m n} (f : Arrow k m) (g : Arrow m n) (x : obj n),
    act f (act g x) = act (f.comp g) x
structure Map (X Y : Simp) where
  app : ∀ {m}, X.obj m → Y.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m), app (X.act f x) = Y.act f (app x)
structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y : Simp} {A B C : Sub X}
def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x),
    val (X.act f x) (A.stable f h) = Z.act f (val x h)
variable {X Y K L P D : Simp} {A B C : Sub X} {U V : Sub Y}
def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L where
  val x h := p.app (f.val x h)
  natural b x h := by rw [f.natural, p.natural]
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
def Lifts (p : Map K L) (h : Below A B) : Prop :=
  ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b
def TrivialFibration {X Y : Simp} (p : Map X Y) :=
  ∀ {Z : Simp} {U V : Sub Z} (u : Below U V), Lifts p u
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
def Cylinder.const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
open Cylinder (const)
structure Homotopy (a b : Map X Y) where
  run : ∀ {n}, X.obj n → Arrow n 1 → Y.obj n
  natural : ∀ {m n} (u : Arrow m n) (x : X.obj n) t,
    run (X.act u x) (u.comp t) = Y.act u (run x t)
  start : ∀ {n} (x : X.obj n), run x (const 0 n) = a.app x
  finish : ∀ {n} (x : X.obj n), run x (const 1 n) = b.app x
inductive Homotopic : Map X Y → Map X Y → Prop where
  | step {a b : Map X Y} : Homotopy a b → Homotopic a b
  | symm {a b : Map X Y} : Homotopic a b → Homotopic b a
  | trans {a b c : Map X Y} : Homotopic a b → Homotopic b c → Homotopic a c
def HEquiv (a : Map X Y) := ∃ g : Map Y X,
  Homotopic (a.thenMap g) (identity X) ∧ Homotopic (g.thenMap a) (identity Y)
theorem Arrow.ext {m n} {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun i => funext (e i)
  rfl
def Arrow.pick {n} (i : Fin (n+1)) : Arrow 0 n :=
  ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => Nat.le_refl _⟩
def discrete (D : Type) : Simp where
  obj _ := D
  act _ := id
  ident _ := rfl
  comp _ _ _ := rfl
def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
end WeakUnits.Pasting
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
structure Pre (C : Cat) where
  obj : C.Obj → Simp
  act : ∀ {x y}, C.hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (t : (obj z).obj n),
    (act f).app ((act g).app t) = (act (C.mul f g)).app t
variable {C : Cat}
structure Transform (F G : Pre C) where
  val : ∀ x, Map (F.obj x) (G.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (t : (F.obj y).obj n),
    (val x).app ((F.act f).app t) = (G.act f).app ((val y).app t)

def times (K L : Simp) : Simp where
  obj n := K.obj n × L.obj n
  act u t := (K.act u t.1,L.act u t.2)
  ident t := Prod.ext (K.ident t.1) (L.ident t.2)
  comp u v t := Prod.ext (K.comp u v t.1) (L.comp u v t.2)
def Transform.id (X : Pre C) : Transform X X := ⟨fun x => Pasting.identity (X.obj x),fun _ _ => rfl⟩
def Transform.thenMap {F G K : Pre C} (a : Transform F G) (b : Transform G K) :
    Transform F K where
  val x := (a.val x).thenMap (b.val x)
  natural := by
    intro x y n f t
    exact (congrArg (fun z => (b.val x).app z) (a.natural f t)).trans (b.natural f _)

/-- Extension against all objectwise monomorphisms satisfying an
additional test P, such as objectwise weak equivalence. -/
def InjectiveFor (P : ∀ {K L : Simp}, Map K L → Prop) (X : Pre C) : Prop :=
  ∀ {F G : Pre C} (a : Transform F G),
    (∀ y n, Function.Injective (@Map.app _ _ (a.val y) n)) →
    (∀ y, P (a.val y)) → ∀ b : Transform F X, ∃ c : Transform G X, a.thenMap c = b
end WeakUnits.Theta

namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z A B : Simp} {U V : Sub K} {n : Nat}
namespace Track
abbrev slab (K : Simp) := times K (simplex 1)

def line (U : Sub K) : Sub (slab K) where
  has t := U.has t.1
  stable u _ h := U.stable u h
def along (p : PartialMap (line U) X) (i : Fin 2) : PartialMap U X :=
  ⟨fun x h => p.val (x,const i _) h,fun u x h => p.natural u (x,const i _) h⟩
theorem mono (u : Below U V) : Below (line U) (line V) := fun t h => u t.1 h
end Track
open Track
namespace PathObject
def ExtendAt (X : Simp) (i : Fin 2) (u : Below U V) :=
  ∀ (a : PartialMap (line U) X) (b : PartialMap V X), along a i = b.restr u →
    ∃ d : PartialMap (line V) X, d.restr (mono u) = a ∧ along d i = b
end PathObject
open PathObject
def functions (X Y : Simp) : Simp where
  obj n := Map (times X (simplex n)) Y
  act u p :=
    { app := fun t => p.app (t.1,t.2.comp u)
      natural := fun v t => p.natural v (t.1,t.2.comp u) }
  ident _ := rfl
  comp _ _ _ := rfl

namespace Functions

def change (a : Map X Y) (b : Map A B) : Map (functions Y A) (functions X B) where
  app t :=
    { app := fun x => b.app (t.app (a.app x.1,x.2))
      natural := fun u x =>
        (congrArg (fun y => b.app (t.app (y,u.comp x.2))) (a.natural u x.1)).trans
          ((congrArg b.app (t.natural u (a.app x.1,x.2))).trans (b.natural u _)) }
  natural _ _ := rfl

def pre (a : Map X Y) (A) := change a (identity A)
end Functions
/-- Homotopy extension from either end of a cylinder, for all inclusions. -/
def CylinderKan (X : Simp) : Prop :=
  ∀ {K : Simp} {U V : Sub K} (i : Fin 2) (u : Below U V), ExtendAt X i u

/-- Weak equivalences are detected by mapping into Kan complexes. -/
def WeakMap (f : Map X Y) : Prop :=
  ∀ {K}, CylinderKan K → HEquiv (Functions.pre f K)
/-- A path of vertices, allowing either orientation. -/
inductive ConnectedBy (X : Simp) : X.obj 0 → X.obj 0 → Prop
  | edge (z : X.obj 1) : ConnectedBy X (X.act (Cylinder.const 0 0) z) (X.act (Cylinder.const 1 0) z)
  | rev {x y} : ConnectedBy X x y → ConnectedBy X y x
  | join {x y z} : ConnectedBy X x y → ConnectedBy X y z → ConnectedBy X x z

def Meets (d : Map X Y) (y : Y.obj 0) : Prop := ∃ x, ConnectedBy Y (d.app x) y

/-- Every family whose vertices lie in identity components is homotopic
to the family of identities at its sources. -/
def IdentityFamilies (d : Map X Y) (r : Map Y X) : Prop :=
  ∀ {Z : Simp} (g : Map Z Y), (∀ z : Z.obj 0, Meets d (g.app z)) →
    Homotopic ((g.thenMap r).thenMap d) g
/-! ## Strings, indexing categories and rectangular presheaves -/
variable {r : Nat}

structure StringDiagram (r : Nat) where
  points : Simp
  edge : Fin r → Simp
  src : ∀ i, Map (edge i) points
  dst : ∀ i, Map (edge i) points

namespace StringDiagram
variable {P Q R : StringDiagram r}

structure Entry (P : StringDiagram r) (n : Nat) where
  vertex : Fin (r+1) → P.points.obj n
  column : ∀ i, (P.edge i).obj n
  left : ∀ i, (P.src i).app (column i) = vertex i.castSucc
  right : ∀ i, (P.dst i).app (column i) = vertex i.succ

theorem Entry.ext {a b : Entry P n} (h : ∀ i, a.vertex i = b.vertex i)
    (k : ∀ i, a.column i = b.column i) : a = b := by
  cases a
  cases b
  cases funext h
  cases funext k
  rfl

def strings (P : StringDiagram r) : Simp where
  obj := P.Entry
  act u t :=
    { vertex i := P.points.act u (t.vertex i)
      column i := (P.edge i).act u (t.column i)
      left i := ((P.src i).natural u _).trans (congrArg (P.points.act u) (t.left i))
      right i := ((P.dst i).natural u _).trans (congrArg (P.points.act u) (t.right i)) }
  ident _ := Entry.ext (fun _ => P.points.ident _) (fun i => (P.edge i).ident _)
  comp u v _ := Entry.ext (fun _ => P.points.comp u v _) (fun i => (P.edge i).comp u v _)
end StringDiagram
end WeakUnits.Pasting

namespace WeakUnits.Pasting.Graph
variable {m : Nat}
def collapse (m : Nat) : Arrow m 0 where
  atV _ _ := 0
  bound _ _ := Nat.le_refl _
  mono _ _ _ _ _ := Nat.le_refl _
end WeakUnits.Pasting.Graph
namespace WeakUnits.Theta
open Pasting (Arrow)
variable {n : Nat}
namespace Strings
def endpoints (i j : Nat) (h : i ≤ j) (k : j ≤ n) : Arrow 1 n where
  atV a _ := if a = 0 then i else j
  bound _ _ := by split; exact Nat.le_trans h k; exact k
  mono a b _ _ e := by
    split <;> split
    · exact Nat.le_refl _
    · exact h
    · rename_i ha hb
      exact False.elim (ha (Nat.eq_zero_of_le_zero (Nat.le_trans e (Nat.le_of_eq hb))))
    · exact Nat.le_refl _
end Strings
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
namespace Positive.Rect
def delta (C : Cat) : Cat where
  Obj := Nat × C.Obj
  hom x y := Arrow x.1 y.1 × C.hom x.2 y.2
  unit _ := (Arrow.ident _,C.unit _)
  mul f g := (f.1.comp g.1,C.mul f.2 g.2)
  left f := Prod.ext rfl (C.left f.2)
  right f := Prod.ext rfl (C.right f.2)
  assoc f g h := Prod.ext rfl (C.assoc f.2 g.2 h.2)
  pt := (0,C.pt)
  last x := (Pasting.Graph.collapse x.1,C.last x.2)
  unique f := Prod.ext (Arrow.ext fun i h => Nat.eq_zero_of_le_zero (f.1.bound i h)) (C.unique f.2)
/-- The product of n copies of the simplex category, outer coordinate first. -/
def product : Nat → Cat :=
  Nat.rec base (fun _ C => delta C)
end Positive.Rect
end WeakUnits.Theta

/-! ## Complete n-fold Segal spaces with discrete top homotopy types -/
namespace WeakUnits.Theta.Positive.Rect.Direct
open Pasting (Arrow Simp Map HEquiv WeakMap StringDiagram)
variable {C : Cat} {x y : C.Obj} {a m n : Nat} {Y : Pre (delta C)}
noncomputable section
open Strings (endpoints)
def row (Y : Pre (delta C)) (a : Nat) : Pre C where
  obj t := Y.obj (a,t)
  act {s t} f := Y.act (x := (a,s)) (y := (a,t)) (Arrow.ident a,f)
  ident {t _} z := Y.ident (x := (a,t)) z
  comp {s t r _} f g z :=
    Y.comp (x := (a,s)) (y := (a,t)) (z := (a,r)) (Arrow.ident a,f) (Arrow.ident a,g) z

def along (Y : Pre (delta C)) (t : C.Obj) (u : Arrow m n) :
    Map (Y.obj (n,t)) (Y.obj (m,t)) := Y.act (u,C.unit t)

def string (Y : Pre (delta C)) (a : Nat) (t : C.Obj) : StringDiagram a where
  points := Y.obj (0,t)
  edge _ := Y.obj (1,t)
  src _ := along Y t (Arrow.pick (⟨0,Nat.zero_lt_succ 1⟩ : Fin 2))
  dst _ := along Y t (Arrow.pick (⟨1,Nat.lt_succ_self 1⟩ : Fin 2))

/-- The equivalence must be the particular map restricting to vertices
and successive edges. -/
def Spines (Y : Pre (delta C)) : Prop :=
  ∀ a t, ∃ f : Map (Y.obj (a,t)) (string Y a t).strings, HEquiv f ∧
    ∀ {n} (z : (Y.obj (a,t)).obj n),
    (∀ i, (f.app z).vertex i = (along Y t (Arrow.pick i)).app z) ∧
    (∀ j, (f.app z).column j =
      (along Y t (endpoints j.val (j.val+1) (Nat.le.step Nat.le.refl) j.isLt)).app z)
open Pasting (Meets IdentityFamilies)

def unit (Y : Pre (delta C)) := along Y C.pt (Pasting.Graph.collapse 1)
def src (Y : Pre (delta C)) := (string Y 1 C.pt).src (Fin.last 0)

/-- The outer identity degeneracy covers a union of components up to
homotopy. The middle edge of a two-out-of-six diagram lies in it. -/
def Complete (Y : Pre (delta C)) : Prop :=
  IdentityFamilies (unit Y) (src Y) ∧
  ∀ t : (Y.obj (3,C.pt)).obj 0,
    Meets (unit Y) ((along Y C.pt (endpoints 0 2 (by decide) (by decide))).app t) →
    Meets (unit Y) ((along Y C.pt (endpoints 1 3 (by decide) (by decide))).app t) →
    Meets (unit Y) ((along Y C.pt (endpoints 1 2 (by decide) (by decide))).app t)

def Iterated : (n : Nat) → Pre (product n) → Prop
  | 0, U => InjectiveFor WeakMap U
  | n+1, U => InjectiveFor WeakMap U ∧
      (∀ t, HEquiv (U.act (x := (0,t)) (y := (0,(product n).pt))
        (Arrow.ident 0,(product n).last t))) ∧
      Spines U ∧ Complete U ∧ ∀ a, Iterated n (row (C := product n) U a)
abbrev Pair (Y : Pre (delta C)) := Fin 2 → (Y.obj (0,C.pt)).obj 0

def objAt (Y : Pre (delta C)) (x : C.Obj) (v : (Y.obj (0,C.pt)).obj 0) :=
  ((row Y 0).act (C.last x)).app v

def Endpoints (Y : Pre (delta C)) (z : Pair Y) (x : C.Obj) (v : (Y.obj (1,x)).obj n) :=
  (fun i : Fin 2 => (along Y x (Arrow.pick i)).app v) =
  fun i => (Y.obj (0,x)).act (Pasting.Graph.collapse n) (objAt Y x (z i))

def fixed (Y : Pre (delta C)) (z : Pair Y) (x : C.Obj) : Simp where
  obj n := {v : (Y.obj (1,x)).obj n // Endpoints Y z x v}
  act u v := ⟨(Y.obj (1,x)).act u v.val,funext fun i =>
    ((along Y x (Arrow.pick i)).natural u v.val).trans
      ((congrArg ((Y.obj (0,x)).act u) (congrFun v.property i)).trans
        ((Y.obj (0,x)).comp u (Pasting.Graph.collapse _) _))⟩
  ident v := Subtype.ext ((Y.obj (1,x)).ident v.val)
  comp u w v := Subtype.ext ((Y.obj (1,x)).comp u w v.val)

theorem objAt_nat (f : C.hom x y) (v : (Y.obj (0,C.pt)).obj 0) :
    ((row Y 0).act f).app (objAt Y y v) = objAt Y x v :=
  ((row Y 0).comp f (C.last y) v).trans
    (congrArg (fun g => ((row Y 0).act (x := x) (y := C.pt) g).app v) (C.unique _))

theorem along_nat (f : C.hom x y) (i : Fin 2) (v : (Y.obj (1,y)).obj n) :
    (along Y x (Arrow.pick i)).app (((row Y 1).act f).app v) =
      ((row Y 0).act f).app ((along Y y (Arrow.pick i)).app v) := by
  refine (Y.comp (x := (0,x)) (y := (1,x)) (z := (1,y))
    (Arrow.pick i,C.unit x) (Arrow.ident 1,f) v).trans ?_
  refine Eq.trans ?_ (Y.comp (x := (0,x)) (y := (0,y)) (z := (1,y))
    (Arrow.ident 0,f) (Arrow.pick i,C.unit y) v).symm
  exact congrArg (fun u => (Y.act (x := (0,x)) (y := (1,y)) u).app v)
    (Prod.ext rfl ((C.left f).trans (C.right f).symm))

def hom (Y : Pre (delta C)) (z : Pair Y) : Pre C where
  obj x := fixed Y z x
  act {x _} f :=
    { app := fun v => ⟨((row Y 1).act f).app v.val,funext fun i =>
        (along_nat f i v.val).trans
          ((congrArg ((row Y 0).act f).app (congrFun v.property i)).trans
            ((((row Y 0).act f).natural (Pasting.Graph.collapse _) _).trans
              (congrArg ((Y.obj (0,x)).act (Pasting.Graph.collapse _)) (objAt_nat f _))))⟩
      natural := fun u v => Subtype.ext (((row Y 1).act f).natural u v.val) }
  ident v := Subtype.ext ((row Y 1).ident v.val)
  comp f g v := Subtype.ext ((row Y 1).comp f g v.val)

def TopDiscrete : (n : Nat) → Pre (product n) → Prop :=
  Nat.rec (motive := fun n => Pre (product n) → Prop)
    (fun U => ∃ (D : Type) (p : Map (U.obj ()) (Pasting.discrete D)), HEquiv p)
    (fun n P U => ∀ z : Pair (C := product n) U, P (hom U z))
open Ordinary (Relative)

def category (P : Pre C → Prop) : Relative.{1,0} where
  Obj := {X : Pre C // P X}
  Hom X Y := Transform X.val Y.val
  one _ := Transform.id _
  mul f g := f.thenMap g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := ∀ t, WeakMap (f.val t)

/-- All transformations between the specified diagrams, with pointwise
weak equivalences of simplicial sets. -/
def models (n : Nat) :=
  category (C := product n) fun U => Iterated n U ∧ TopDiscrete n U

open Ordinary (RelFun Change Zigzag)
universe i j
variable {n : Nat}
def Resolves {I : Relative.{i,j}} (A B : RelFun I (models n)) :=
  ∃ (H : RelFun I (models n)) (p : Change H A) (q : Change H B),
    (∀ X t, Pasting.TrivialFibration ((p.val X).val t)) ∧
      ∀ X t, Pasting.TrivialFibration ((q.val X).val t)

theorem grid_spans {I : Relative.{i,j}} (A B : RelFun I (models n)) :
    Zigzag A B ↔ Resolves A B := by sorry
end
end WeakUnits.Theta.Positive.Rect.Direct
namespace WeakUnits.Tamsamani
open Ordinary (Relative RelFun Change)
open Recursive.Essential (tupleSets)
open Theta.Positive.Rect.Direct (models)
noncomputable section
def DetectsWeak {C D : Relative.{1,0}} (F : RelFun C D) : Prop :=
  ∀ {X Y} (f : C.Hom X Y), D.weak (F.map f) ↔ C.weak f
/-- Completion and discretization detect weak equivalences. Their
comparisons have the shapes id → GF and id → L ← H → FG. -/
theorem proposition_diagrams (n : Nat) :
    ∃ (F : RelFun (tupleSets.{0} n) (models n)) (G : RelFun (models n) (tupleSets.{0} n)),
      DetectsWeak F ∧ DetectsWeak G ∧
      Nonempty (Change (.identity _) (F.follow G)) ∧
      ∃ L H : RelFun (models n) (models n),
        Nonempty (Change (.identity _) L) ∧ Nonempty (Change H L) ∧
        Nonempty (Change H (G.follow F)) := by sorry

open Ordinary (Zigzag)
open Theta.Positive.Rect.Direct (Resolves)
universe i j
/-- One common resolution detects all three diagram comparisons.
Each of its projections is a trivial fibration at every object and shape. -/
theorem proposition_resolutions (n : Nat) :
    ∃ (F : RelFun (tupleSets.{0} n) (models n)) (G : RelFun (models n) (tupleSets.{0} n)),
      DetectsWeak F ∧ DetectsWeak G ∧ Nonempty (Change (.identity _) (F.follow G)) ∧
      Resolves (G.follow F) (.identity _) ∧ ∀ I : Relative.{i,j},
        (∀ A B : RelFun I (tupleSets.{0} n),
          Zigzag A B ↔ Resolves (A.follow F) (B.follow F)) ∧
        (∀ X Y : RelFun I (models n), Resolves X Y ↔ Zigzag (X.follow G) (Y.follow G)) ∧
        ∀ (A : RelFun I (tupleSets.{0} n)) (X : RelFun I (models n)),
          Resolves (A.follow F) X ↔ Zigzag A (X.follow G) := by sorry
end
end WeakUnits.Tamsamani
