module
public import Std

@[expose] public section
/-!
# Small diagrams and complete Segal localizations
One inverse law is tested on every small diagram. A single zigzag
works globally for the other. All simplicial subsets test the mapping
property, and the walking isomorphism tests invertibility.
-/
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
structure Relative extends Category.{u,v} where
  weak : ∀ {a b}, Hom a b → Prop
structure RelFun (C : Relative.{u,v}) (D : Relative.{w,z})
    extends Fun C.toCategory D.toCategory where
  weak : ∀ {a b} (f : C.Hom a b), C.weak f → D.weak (map f)
variable {C : Relative.{u,v}} {D : Relative.{w,z}}
def RelFun.identity (C : Relative) : RelFun C C :=
  ⟨⟨id, fun f => f, fun _ => rfl, fun _ _ => rfl⟩, fun _ w => w⟩
def RelFun.follow {E : Relative} (F : RelFun C D) (G : RelFun D E) : RelFun C E :=
  ⟨⟨fun x => G.obj (F.obj x), fun f => G.map (F.map f),
    fun x => by rw [F.one,G.one], fun f g => by rw [F.mul,G.mul]⟩,
    fun f h => G.weak _ (F.weak f h)⟩

variable {C D : Relative.{1,0}} {I : Relative.{u,v}}
noncomputable section
structure Change (u v : RelFun I C) where
  val : ∀ x, C.Hom (u.obj x) (v.obj x)
  weak : ∀ x, C.weak (val x)
  natural : ∀ {x y} (f : I.Hom x y), C.mul (u.map f) (val y) = C.mul (val x) (v.map f)
inductive Zigzag : RelFun I C → RelFun I C → Prop
  | step {u v} : Change u v → Zigzag u v
  | refl (u) : Zigzag u u
  | rev {u v} : Zigzag u v → Zigzag v u
  | join {u v w} : Zigzag u v → Zigzag v w → Zigzag u w
def OnDiagrams (F : RelFun C C) : Prop := ∀ (I : Relative.{0,0}) (u : RelFun I C), Zigzag u (u.follow F)
def DiagramInverses (F : RelFun C D) (G : RelFun D C) : Prop :=
  OnDiagrams (F.follow G) ∧ Zigzag (.identity D) (G.follow F)
end
end WeakUnits.Ordinary
namespace WeakUnits.Tamsamani
universe u v w

/-- A monotone map of nonempty finite ordinals. -/
structure Delta (k l : Nat) where
  app : Fin (k+1) → Fin (l+1)
  mono : ∀ i j, i ≤ j → app i ≤ app j

namespace Delta
variable {k l m : Nat}

def ident (k : Nat) : Delta k k := ⟨id, fun _ _ h => h⟩
def comp (f : Delta k l) (g : Delta l m) : Delta k m :=
  ⟨fun i => g.app (f.app i), fun i j h => g.mono _ _ (f.mono i j h)⟩
def point (i : Fin (k+1)) : Delta 0 k := ⟨fun _ => i, fun _ _ _ => Fin.le_refl i⟩
def drop (k : Nat) : Delta k 0 := ⟨fun _ => 0, fun _ _ _ => Fin.le_refl _⟩
end Delta

/-- The first coordinate is outermost. -/
def Shape : Nat → Type
  | 0 => Unit
  | n+1 => Nat × Shape n

/-- The horizontal maps of a rectangular multisimplex. -/
def Op : {n : Nat} → Shape n → Shape n → Type
  | 0, _, _ => Unit
  | n+1, p, q => Delta p.1 q.1 × Op (n := n) p.2 q.2

namespace Op

def ident : {n : Nat} → (p : Shape n) → Op p p
  | 0, _ => ()
  | n+1, p => (Delta.ident p.1, ident (n := n) p.2)

def comp : {n : Nat} → {p q r : Shape n} → Op p q → Op q r → Op p r
  | 0, _, _, _, _, _ => ()
  | n+1, _, _, _, f, g => (f.1.comp g.1, comp (n := n) f.2 g.2)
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

def id (X : Space n) : Hom X X := ⟨fun x => x,fun _ _ _ => rfl⟩
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨fun x => g.app (f.app x),fun a s x => by rw [f.nat,g.nat]⟩
end Hom
namespace Transfer

variable {n m r j k l : Nat} {p q : Shape n} {B X Y : Space.{u} n}

/-- A subpresheaf specified as a stable predicate in all directions. -/
structure Part (B : Space n) where
  has : ∀ {p k}, B.pt p k → Prop
  stable : ∀ {p q k l} (b : Op p q) (s : Delta k l) {x : B.pt q l},
    has x → has (B.res b s x)

def Part.obj (A : Part B) : Space n where
  pt p k := {x : B.pt p k // A.has x}
  res b s x := ⟨_,A.stable b s x.property⟩
  ident x := Subtype.ext (B.ident x.val)
  comp b c s t x := Subtype.ext (B.comp b c s t x.val)
def cylinder (B : Space n) : Space n where
  pt p k := Delta k 1 × B.pt p k
  res b s x := (s.comp x.1,B.res b s x.2)
  ident x := Prod.ext rfl (B.ident x.2)
  comp b c s t x := Prod.ext rfl (B.comp b c s t x.2)
end Transfer
end WeakUnits.Tamsamani
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
def incl {B : Space.{u} n} (A : Part B) : Hom A.obj B :=
  ⟨fun x => x.val,fun _ _ _ => rfl⟩
abbrev atTime (i : Fin 2) (k : Nat) : Delta k 1 := (Delta.drop k).comp (Delta.point i)
def atEnd (i : Fin 2) (X : Space.{u} n) : Hom X (cylinder X) :=
  ⟨fun x => (atTime i _,x),fun _ _ _ => rfl⟩
def tube {X : Space.{u} n} (A : Part X) (i : Fin 2) : Part (cylinder X) where
  has {p k} t := A.has t.2 ∨ t.1 = atTime i k
  stable := by
    rintro p q k l b s ⟨t,x⟩ h
    change A.has x ∨ t = atTime i l at h
    rcases h with h|rfl
    · exact .inl (A.stable b s h)
    exact .inr rfl
def prod (A : Space.{u} n) (B : Space.{v} n) : Space.{max u v} n where
  pt p k := A.pt p k × B.pt p k
  res b s x := (A.res b s x.1,B.res b s x.2)
  ident _ := Prod.ext (A.ident _) (B.ident _)
  comp a b s t _ := Prod.ext (A.comp a b s t _) (B.comp a b s t _)
def vert (n : Nat) (T : Space.{w} 0) : Space.{w} n where
  pt _ k := T.pt () k
  res _ s t := T.res () s t
  ident _ := T.ident _
  comp _ _ _ _ _ := T.comp () () _ _ _
section
variable {A : Space.{u} n} {B : Space.{v} n}
def evaluate (h : Hom (cylinder A) B) (i : Fin 2) : Hom A B := (atEnd i A).comp h

inductive Homotopic : Hom A B → Hom A B → Prop where
  | edge (h : Hom (cylinder A) B) : Homotopic (evaluate h 0) (evaluate h 1)
  | refl (f) : Homotopic f f
  | symm {f g} : Homotopic f g → Homotopic g f
  | trans {f g h} : Homotopic f g → Homotopic g h → Homotopic f h
end
namespace CSS
/-- The discrete horizontal simplex Δ[m]. -/
def row (m : Nat) : Space.{0} 1 where
  pt p _ := Delta p.1 m
  res a _ x := a.1.comp x
  ident _ := rfl
  comp _ _ _ _ _ := rfl
/-- The union of the consecutive edges, including the vertices. -/
def spine (m : Nat) : Part (row m) where
  has a := ∀ i j, (a.app i).val ≤ (a.app j).val + 1
  stable a _ _ h := fun i j => h (a.1.app i) (a.1.app j)

/-- The nerve of the groupoid on two uniquely isomorphic objects. -/
def walking : Space.{0} 1 where
  pt p _ := Fin (p.1+1) → Fin 2
  res a _ x := fun i => x (a.1.app i)
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def origin : Part walking where
  has a := ∀ i, a i = 0
  stable a _ _ h := fun i => h (a.1.app i)
end CSS
namespace MG
open Ordinary (Relative RelFun DiagramInverses)
variable {C D : Relative.{1,0}}
/-- The nerve of a large category, taken discrete in the space direction. -/
structure Chain (C : Relative.{1,0}) (m : Nat) where
  point : Fin (m+1) → C.Obj
  arrow : ∀ {i j}, i ≤ j → C.Hom (point i) (point j)
  unit : ∀ i, arrow (Fin.le_refl i) = C.one (point i)
  law : ∀ {i j k} (h : i ≤ j) (l : j ≤ k), C.mul (arrow h) (arrow l) = arrow (Fin.le_trans h l)

def Chain.pull (x : Chain C m) (e : Delta k m) : Chain C k :=
  ⟨fun i => x.point (e.app i),fun h => x.arrow (e.mono _ _ h),fun _ => x.unit _,
    fun _ _ => x.law _ _⟩

def ordinary (C : Relative.{1,0}) : Space.{1} 1 where
  pt p _ := Chain C p.1
  res i _ x := x.pull i.1
  ident _ := rfl
  comp _ _ _ _ _ := rfl
def onOrdinary (F : RelFun C D) : Hom (ordinary C) (ordinary D) where
  app x := {
    point i := F.obj (x.point i)
    arrow h := F.map (x.arrow h)
    unit i := (congrArg F.map (x.unit i)).trans (F.one _)
    law h l := (F.mul _ _).symm.trans (congrArg F.map (x.law h l)) }
  nat _ _ _ := rfl
namespace Universal
open CSS (row spine walking origin)
variable {A B : Space.{u} 1} {D : Space.{v} 1} {Z : Space.{1} 1}
    {T : Space.{0} 0} {C : Ordinary.Relative.{1,0}}
abbrev Param (A : Space.{u} 1) (T : Space.{0} 0) := prod A (vert 1 T)

def face (A : Space.{u} 1) (U : Part T) : Hom (Param A U.obj) (Param A T) :=
  ⟨fun x => (x.1,x.2.val),fun _ _ _ => rfl⟩

def tensorMap (i : Hom A D) (T : Space.{0} 0) : Hom (Param A T) (Param D T) :=
  ⟨fun x => (i.app x.1,x.2),fun b s x => Prod.ext (i.nat b s x.1) rfl⟩

def Extension (i : Hom A D) (Z : Space.{1} 1) :=
  ∀ {T : Space.{0} 0} (U : Part T) (a : Hom (Param D U.obj) Z) (b : Hom (Param A T) Z),
    (tensorMap i U.obj).comp a = (face A U).comp b →
    ∃ w : Hom (Param D T) Z, (face D U).comp w = a ∧ (tensorMap i T).comp w = b

def Target (Z : Space.{1} 1) :=
  (∀ {B : Space.{0} 1} (U : Part B) (j : Fin 2) (a : Hom (tube U j).obj Z),
    ∃ v : Hom (cylinder B) Z, (incl _).comp v = a) ∧
  (∀ m, Extension (incl (spine m)) Z) ∧ Extension (incl origin) Z

def Coherent (Z : Space.{1} 1) (x : Z.pt (1,()) 0) :=
  ∃ g : Hom walking Z, g.app (p := (1,())) (k := 0) id = x

def Valid (g : Hom (Param (ordinary C) T) Z) :=
  ∀ x : Chain C 1, C.weak (x.arrow (Fin.le_last (Fin.last 0).castSucc)) →
    ∀ t : T.pt () 0, Coherent Z (g.app (x,t))

def Along {A : Space.{1} 1} (i : Hom (ordinary C) A)
    (U : Part T) (a : Hom (Param A U.obj) Z) (b : Hom (Param (ordinary C) T) Z) :=
  ∃ w : Hom (Param A T) Z, (face A U).comp w = a ∧ (tensorMap i T).comp w = b

variable {C D : Relative.{1,0}} {A B : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B}
    {F : RelFun C D} {G : RelFun D C}
/-- A complete Segal space under the ordinary nerve. An extension with
prescribed boundary exists exactly for families inverting the marked
arrows. The walking isomorphism tests invertibility of each edge. -/
def Localizes (i : Hom (ordinary C) A) : Prop :=
  Target A ∧
  (∀ {Z : Space.{1} 1}, Target Z → ∀ {T : Space.{0} 0} (U : Part T)
    (a : Hom (Param A U.obj) Z) (b : Hom (Param (ordinary C) T) Z),
    (tensorMap i U.obj).comp a = (face _ U).comp b → (Along i U a b ↔ Valid b))

theorem existence (C : Relative.{1,0}) :
    ∃ (A : Space.{1} 1) (i : Hom (ordinary C) A), Localizes i := by sorry

/-- The triangles on the two ordinary nerves commute by equality.
For other lifts only homotopy commutativity of these triangles is needed.
No global natural zigzag is assumed on the first relative category. -/
theorem comparison (h : DiagramInverses F G)
    (u : Localizes i) (v : Localizes j) :
    (∃ (f : Hom A B) (g : Hom B A),
      i.comp f = (onOrdinary F).comp j ∧ j.comp g = (onOrdinary G).comp i ∧
      Homotopic (Hom.id A) (f.comp g) ∧ Homotopic (Hom.id B) (g.comp f)) ∧
    ∀ (f : Hom A B) (g : Hom B A),
      Homotopic (i.comp f) ((onOrdinary F).comp j) →
      Homotopic (j.comp g) ((onOrdinary G).comp i) →
      Homotopic (Hom.id A) (f.comp g) ∧ Homotopic (Hom.id B) (g.comp f) := by sorry
end Universal
end MG
end
end WeakUnits.Rezk.Kan
