module
public import Std

@[expose] public section

/-!
# Relative nerves, resolutions and homotopy inverses
For a full subcategory containing the image of a relative endofunctor,
a natural weak comparison to the identity gives explicit homotopies
on the two bisimplicial nerves. The comparison must be natural on all
arrows at once. This stronger input is available for free resolutions
of strict globular structures. Conversely, a vertical homotopy of
relative nerve maps recovers a weak natural comparison.
-/

namespace WeakUnits.Ordinary
universe u v w z
/-- A category with composition in execution order. -/
structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : ∀ a, Hom a a
  mul : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  left : ∀ {a b} (f : Hom a b), mul (one a) f = f
  right : ∀ {a b} (f : Hom a b), mul f (one b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    mul (mul f g) h = mul f (mul g h)
/-- An identity and composition preserving map. -/
structure Fun (C : Category.{u,v}) (D : Category.{w,z}) where
  obj : C.Obj → D.Obj
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  one : ∀ a, map (C.one a) = D.one (obj a)
  mul : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    map (C.mul f g) = D.mul (map f) (map g)
/-- A category with marked arrows. Saturation is unnecessary here. -/
structure Relative extends Category.{u,v} where
  weak : ∀ {a b}, Hom a b → Prop
/-- A functor preserving the designated weak arrows. -/
structure RelFun (C : Relative.{u,v}) (D : Relative.{w,z})
    extends Fun C.toCategory D.toCategory where
  weak : ∀ {a b} (f : C.Hom a b), C.weak f → D.weak (map f)
variable {C : Relative.{u,v}} {D : Relative.{w,z}}
/-- The identity relative functor, preserving all markings. -/
def RelFun.identity (C : Relative) : RelFun C C where
  obj := id
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ w := w
/-- Composition of relative functors in execution order. -/
def RelFun.follow {E : Relative} (F : RelFun C D) (G : RelFun D E) : RelFun C E where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  one x := by rw [F.one,G.one]
  mul f g := by rw [F.mul,G.mul]
  weak f h := G.weak _ (F.weak f h)
/-- An arrow with its two endpoints. -/
structure Edge (C : Relative) where
  a : C.Obj
  b : C.Obj
  arrow : C.Hom a b
/-- A diagram on the graph of the selected arrows. No square relations
are needed in its interior. -/
structure Diagram (C : Relative) (K : Edge C → Prop) where
  obj : C.Obj → C.Obj
  map : ∀ e, K e → C.Hom (obj e.a) (obj e.b)
/-- Retain all objects and only the arrow constraints in K. -/
def restrict (F : RelFun C C) (K : Edge C → Prop) : Diagram C K :=
  ⟨F.obj,fun e _ => F.map e.arrow⟩
variable {K : Edge C → Prop} {A B E : Diagram C K}
/-- Objectwise weak comparison commuting along every selected arrow. -/
structure Leg (A B : Diagram C K) where
  atObj : ∀ x, C.Hom (A.obj x) (B.obj x)
  we : ∀ x, C.weak (atObj x)
  square : ∀ e (h : K e),
    C.mul (A.map e h) (atObj e.b) = C.mul (atObj e.a) (B.map e h)
end WeakUnits.Ordinary

namespace WeakUnits.CutMaps
/-- A preorder, considered as a thin category. -/
structure Thin where
  Obj : Type
  le : Obj → Obj → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
/-- A functor between thin categories. -/
structure Map (X Y : Thin) where
  app : X.Obj → Y.Obj
  mono : ∀ {x y}, X.le x y → Y.le (app x) (app y)
namespace Nerve
/-- The ordinal [n] indexing an n-simplex. -/
def ordinal (n : Nat) : Thin where
  Obj := Fin (n+1)
  le i j := i ≤ j
  refl i := Fin.le_refl i
  trans := Fin.le_trans
end Nerve
end WeakUnits.CutMaps

namespace WeakUnits.Tamsamani
universe u v w
/-- A monotone map of nonempty finite ordinals. -/
structure Delta (k l : Nat) where
  app : Fin (k+1) → Fin (l+1)
  mono : ∀ i j, i ≤ j → app i ≤ app j
namespace Delta
variable {k l m : Nat}
/-- Identity on [k]. -/
def ident (k : Nat) : Delta k k := ⟨id, fun _ _ h => h⟩
/-- First f, then g. -/
def comp (f : Delta k l) (g : Delta l m) : Delta k m :=
  ⟨fun i => g.app (f.app i), fun i j h => g.mono _ _ (f.mono i j h)⟩
/-- Vertex i of [k]. -/
def point (i : Fin (k+1)) : Delta 0 k := ⟨fun _ => i, fun _ _ _ => Fin.le_refl i⟩
/-- Unique map to [0]. -/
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
/-- Identities in all horizontal variables. -/
def ident : {n : Nat} → (p : Shape n) → Op p p
  | 0, _ => ()
  | n+1, p => (Delta.ident p.1, ident (n := n) p.2)
/-- Coordinatewise composition. -/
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
/-- The identity map of a multisimplicial space. -/ def id (X : Space n) : Hom X X := ⟨fun x => x,fun _ _ _ => rfl⟩
/-- Compose maps at every index. -/ def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨fun x => g.app (f.app x),fun a s x => by rw [f.nat,g.nat]⟩
end Hom
namespace Transfer
/-- Product with the simplicial interval in the vertical coordinate. -/
def cylinder (B : Space n) : Space n where
  pt p k := Delta k 1 × B.pt p k
  res b s x := (s.comp x.1,B.res b s x.2)
  ident x := Prod.ext rfl (B.ident x.2)
  comp b c s t x := Prod.ext rfl (B.comp b c s t x.2)
end Transfer
/-- The class of weak arrows is closed under composition. -/
def Recursive.Closed (C : Ordinary.Relative.{u,v}) : Prop :=
  ∀ {a b c} {f : C.Hom a b} {g : C.Hom b c},
    C.weak f → C.weak g → C.weak (C.mul f g)
end WeakUnits.Tamsamani

namespace WeakUnits.Rezk
open WeakUnits.Ordinary WeakUnits.CutMaps WeakUnits.Tamsamani
universe u v w z
variable {C : Ordinary.Relative.{u,v}} {D : Ordinary.Relative.{w,z}}
/-- A functor out of the product of two thin categories. -/
structure Table (C : Ordinary.Relative) (J K : Thin) where
  atPos : J.Obj → K.Obj → C.Obj
  act : ∀ {s t i j}, J.le s t → K.le i j → C.Hom (atPos s i) (atPos t j)
  unit : ∀ s i, act (J.refl s) (K.refl i) = C.one (atPos s i)
  law : ∀ {s t u i j k} (a : J.le s t) (b : J.le t u) (c : K.le i j) (d : K.le j k),
    C.mul (act a c) (act b d) = act (J.trans a b) (K.trans c d)
variable {J K I L : Thin}
/-- Weak arrows in the first (vertical) coordinate. -/
def Vertical (A : Table C J K) : Prop :=
  ∀ {s t} (h : J.le s t) (i : K.Obj), C.weak (A.act h (K.refl i))
/-- A grid with weak vertical arrows and arbitrary horizontal ones. -/
def Grid (C : Ordinary.Relative) (J K : Thin) := {A : Table C J K // Vertical A}
/-- Restrict a grid in each variable. -/
def pull (a : Map I J) (b : Map L K) (A : Grid C J K) : Grid C I L :=
  ⟨{ atPos := fun s i => A.val.atPos (a.app s) (b.app i)
     act := fun h k => A.val.act (a.mono h) (b.mono k)
     unit := fun s i => A.val.unit (a.app s) (b.app i)
     law := fun p q r t => A.val.law (a.mono p) (a.mono q) (b.mono r) (b.mono t) },
    fun h i => A.property (a.mono h) (b.app i)⟩
/-- Apply a relative functor to a diagram. -/
def send (F : RelFun C D) (A : Grid C J K) : Grid D J K :=
  ⟨{ atPos := fun s i => F.obj (A.val.atPos s i)
     act := fun h k => F.map (A.val.act h k)
     unit := fun s i => (congrArg (fun x => F.map x) (A.val.unit s i)).trans (F.one _)
     law := fun p q r t => (F.mul _ _).symm.trans
       (congrArg (fun x => F.map x) (A.val.law p q r t)) },
    fun h i => F.weak _ (A.property h i)⟩
/-- The thin functor underlying an ordinal map. -/
def ordinalMap {k l} (a : Delta k l) : Map (Nerve.ordinal k) (Nerve.ordinal l) :=
  ⟨a.app, fun h => a.mono _ _ h⟩
/-- The relative Rezk nerve, including horizontal and vertical degeneracies. -/
def nerve (C : Ordinary.Relative) : Space 1 where
  pt p n := Grid C (Nerve.ordinal n) (Nerve.ordinal p.1)
  res a s x := pull (ordinalMap s) (ordinalMap a.1) x
  ident _ := rfl
  comp _ _ _ _ _ := rfl
/-- Postcomposition in both indices. -/
def nerveMap (F : RelFun C D) : Hom (nerve C) (nerve D) where
  app x := send F x
  nat _ _ _ := rfl
/-- The two specific implications from two out of three that we will use. -/
structure WeakLaws (C : Ordinary.Relative) : Prop where
  compose : ∀ {a b c} {f : C.Hom a b} {g : C.Hom b c},
    C.weak f → C.weak g → C.weak (C.mul f g)
  cancel : ∀ {a b c} {f : C.Hom a b} {g : C.Hom b c},
    C.weak g → C.weak (C.mul f g) → C.weak f
/-- A finite zigzag of the specified natural transformations. -/
inductive NaturalChain : RelFun D D → RelFun D D → Prop
  | step {F G} : Leg (restrict F (fun _ => True)) (restrict G (fun _ => True)) →
      NaturalChain F G
  | refl (F) : NaturalChain F F
  | rev {F G} : NaturalChain F G → NaturalChain G F
  | join {F G H} : NaturalChain F G → NaturalChain G H → NaturalChain F H
end WeakUnits.Rezk

namespace WeakUnits.Coreflection
open WeakUnits.Ordinary WeakUnits.CutMaps WeakUnits.Rezk WeakUnits.Tamsamani
universe u v w z
variable (C : Ordinary.Relative.{u,v}) (P : C.Obj → Prop)
/-- The induced marking on a full subcategory. -/
def full : Ordinary.Relative.{u,v} where
  Obj := {x : C.Obj // P x}
  Hom x y := C.Hom x.val y.val
  one x := C.one x.val
  mul f g := C.mul f g
  left f := C.left f
  right f := C.right f
  assoc f g h := C.assoc f g h
  weak f := C.weak f
/-- Include the full subcategory with its induced marking. -/
def incl : RelFun (full C P) C where
  obj x := x.val
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ e := e
variable (R : RelFun C C) (h : ∀ x, P (R.obj x))
/-- The endofunctor with codomain restricted to the specified objects. -/
def resolveInto : RelFun C (full C P) where
  obj x := ⟨R.obj x, h x⟩
  map f := R.map f
  one x := R.one x
  mul f g := R.mul f g
  weak f w := R.weak f w
variable (ε : Leg (restrict R (fun _ => True)) (restrict (.identity C) (fun _ => True)))
/-- Endpoints are in execution order, so this also covers a comparison
from a composite to the identity. -/
structure VerticalHomotopy {X : Space.{u} 1} {Y : Space.{v} 1} (a b : Hom X Y) where
  hom : Hom (Transfer.cylinder X) Y
  start : ∀ {p k} (x : X.pt p k), hom.app (p := p) (k := k)
    ((Delta.drop k).comp (Delta.point 0),x) = a.app x
  finish : ∀ {p k} (x : X.pt p k), hom.app (p := p) (k := k)
    ((Delta.drop k).comp (Delta.point 1),x) = b.app x

include R h ε in
/-- The inclusion and restricted resolution induce inverse maps up to vertical homotopy. -/
theorem nerve_equivalence (laws : WeakLaws C) :
    Nonempty (VerticalHomotopy
      ((nerveMap (incl C P)).comp (nerveMap (resolveInto C P R h))) (Hom.id _)) ∧
    Nonempty (VerticalHomotopy
      ((nerveMap (resolveInto C P R h)).comp (nerveMap (incl C P))) (Hom.id _)) :=
  by sorry

variable {D : Ordinary.Relative.{w,z}} {F G : RelFun D D}

/-- The homotopy can also be detected on the underlying relative functors. -/
theorem nerve_homotopy_iff (laws : WeakLaws D) (one : ∀ x, D.weak (D.one x)) :
    Nonempty (VerticalHomotopy (nerveMap F) (nerveMap G)) ↔
    Nonempty (Leg (restrict F (fun _ => True)) (restrict G (fun _ => True))) :=
  by sorry
end WeakUnits.Coreflection
namespace WeakUnits.Rezk
open Ordinary Tamsamani Coreflection
universe u v w z
variable {X : Space.{u} 1} {Y : Space.{v} 1} {C : Relative.{u,v}} {D : Relative.{w,z}}
/-- The equivalence relation generated by vertical homotopies. -/
inductive VPath : Hom X Y → Hom X Y → Prop
  | step {a b} : VerticalHomotopy a b → VPath a b
  | refl (a) : VPath a a
  | symm {a b} : VPath a b → VPath b a
  | trans {a b c} : VPath a b → VPath b c → VPath a c
/-- A map with a two-sided inverse up to vertical paths. -/ def VerticalEquivalence (f : Hom X Y) : Prop :=
  ∃ q : Hom Y X, VPath (Hom.id X) (f.comp q) ∧ VPath (Hom.id Y) (q.comp f)
/-- Two natural weak zigzags give homotopy inverse maps on the entire nerves. -/
theorem relative_nerve (a : Recursive.Closed C) (b : Recursive.Closed D) {F : RelFun C D} {Q : RelFun D C}
    (l : NaturalChain (.identity C) (F.follow Q))
    (r : NaturalChain (.identity D) (Q.follow F)) : VerticalEquivalence (nerveMap F) := by sorry
end WeakUnits.Rezk
