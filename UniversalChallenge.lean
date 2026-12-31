module
public import Std

@[expose] public section
/-!
# Localization by the relative nerve
The target tests are vertical fibrancy, the Segal spine inclusions and
the walking-isomorphism test. An arrow is inverted if it extends along
the inclusion of the directed edge in the walking isomorphism. The two
statements quantify over every simplicial parameter and subcomplex.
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
/-- A category with marked arrows. Saturation is unnecessary here. -/
structure Relative extends Category.{u,v} where
  weak : ∀ {a b}, Hom a b → Prop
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

/-- Every vertical arrow is weak. -/ def Vertical (A : Table C J K) : Prop :=
  ∀ {s t} (h : J.le s t) (i : K.Obj), C.weak (A.act h (K.refl i))

/-- A rectangular diagram with weak vertical arrows. -/ def Grid (C : Ordinary.Relative) (J K : Thin) := {A : Table C J K // Vertical A}

/-- Pull back a grid along a pair of monotone maps. -/ def pull (a : Map I J) (b : Map L K) (A : Grid C J K) : Grid C I L :=
  ⟨{ atPos := fun s i => A.val.atPos (a.app s) (b.app i)
     act := fun h k => A.val.act (a.mono h) (b.mono k)
     unit := fun s i => A.val.unit (a.app s) (b.app i)
     law := fun p q r t => A.val.law (a.mono p) (a.mono q) (b.mono r) (b.mono t) },
    fun h i => A.property (a.mono h) (b.app i)⟩
/-- View a simplicial operator as a monotone map of finite orders. -/
def ordinalMap {k l} (a : Delta k l) : Map (Nerve.ordinal k) (Nerve.ordinal l) :=
  ⟨a.app, fun h => a.mono _ _ h⟩

/-- The relative Rezk nerve, including horizontal and vertical degeneracies. -/
def nerve (C : Ordinary.Relative) : Space 1 where
  pt p n := Grid C (Nerve.ordinal n) (Nerve.ordinal p.1)
  res a s x := pull (ordinalMap s) (ordinalMap a.1) x
  ident _ := rfl
  comp _ _ _ _ _ := rfl
end WeakUnits.Rezk
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
/-- The inclusion of the indicated subspace. -/ def incl {B : Space.{u} n} (A : Part B) : Hom A.obj B :=
  ⟨fun x => x.val,fun _ _ _ => rfl⟩
/-- The constant simplex at the selected endpoint. -/ abbrev atTime (i : Fin 2) (k : Nat) : Delta k 1 := (Delta.drop k).comp (Delta.point i)
/-- The cylinder on a subspace together with one entire end. -/ def tube {X : Space.{u} n} (A : Part X) (i : Fin 2) : Part (cylinder X) where
  has {p k} t := A.has t.2 ∨ t.1 = atTime i k
  stable := by
    rintro p q k l b s ⟨t,x⟩ h
    change A.has x ∨ t = atTime i l at h
    rcases h with h|rfl
    · exact .inl (A.stable b s h)
    exact .inr rfl
/-- Cartesian product in every degree. -/ def prod (A : Space.{u} n) (B : Space.{v} n) : Space.{max u v} n where
  pt p k := A.pt p k × B.pt p k
  res b s x := (A.res b s x.1,B.res b s x.2)
  ident _ := Prod.ext (A.ident _) (B.ident _)
  comp a b s t _ := Prod.ext (A.comp a b s t _) (B.comp a b s t _)
/-- Keep the vertical simplicial direction and make all other directions constant. -/ def vert (n : Nat) (T : Space.{w} 0) : Space.{w} n where
  pt _ k := T.pt () k
  res _ s t := T.res () s t
  ident _ := T.ident _
  comp _ _ _ _ _ := T.comp () () _ _ _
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

/-- The constant zero strings in the nerve of the walking isomorphism. -/ def origin : Part walking where
  has a := ∀ i, a i = 0
  stable a _ _ h := fun i => h (a.1.app i)
end CSS
namespace MG
open Ordinary (Relative)
open CutMaps.Nerve (ordinal)
variable {C : Relative.{1,0}}

/-- The nerve of a large category, taken discrete in the space direction. -/
structure Chain (C : Relative.{1,0}) (m : Nat) where
  point : Fin (m+1) → C.Obj
  arrow : ∀ {i j}, i ≤ j → C.Hom (point i) (point j)
  unit : ∀ i, arrow (Fin.le_refl i) = C.one (point i)
  law : ∀ {i j k} (h : i ≤ j) (l : j ≤ k), C.mul (arrow h) (arrow l) = arrow (Fin.le_trans h l)

/-- Restrict a chain along a monotone map. -/ def Chain.pull (x : Chain C m) (e : Delta k m) : Chain C k :=
  ⟨fun i => x.point (e.app i),fun h => x.arrow (e.mono _ _ h),fun _ => x.unit _,
    fun _ _ => x.law _ _⟩

/-- The ordinary nerve, discrete in the vertical direction. -/ def ordinary (C : Relative.{1,0}) : Space.{1} 1 where
  pt p _ := Chain C p.1
  res i _ x := x.pull i.1
  ident _ := rfl
  comp _ _ _ _ _ := rfl
/-- Every identity is weak. -/ def Ids (C : Relative.{1,0}) := ∀ x, C.weak (C.one x)

/-- A chain as a grid with identity vertical maps. -/ def column (h : Ids C) (x : Chain C m) (k : Nat) : Grid C (ordinal k) (ordinal m) :=
  ⟨⟨fun _ i => x.point i,fun _ t => x.arrow t,fun _ => x.unit,fun _ _ => x.law⟩,
    fun _ i => (congrArg C.weak (x.unit i)).mpr (h _)⟩

/-- Include the ordinary nerve in the relative nerve. -/ def includeNerve (h : Ids C) : Hom (ordinary C) (nerve C) :=
  ⟨fun x => column h x _,fun _ _ _ => rfl⟩
namespace Universal
open CSS (row spine walking origin)
variable {A B : Space.{u} 1} {D : Space.{v} 1} {Z : Space.{1} 1}
    {T : Space.{0} 0} {C : Ordinary.Relative.{1,0}}
/-- Tensor a simplicial space with the vertical parameter T. -/ abbrev Param (A : Space.{u} 1) (T : Space.{0} 0) := prod A (vert 1 T)

/-- Include a subspace of the parameter. -/ def face (A : Space.{u} 1) (U : Part T) : Hom (Param A U.obj) (Param A T) :=
  ⟨fun x => (x.1,x.2.val),fun _ _ _ => rfl⟩

/-- Apply i while retaining the parameter. -/ def tensorMap (i : Hom A D) (T : Space.{0} 0) : Hom (Param A T) (Param D T) :=
  ⟨fun x => (i.app x.1,x.2),fun b s x => Prod.ext (i.nat b s x.1) rfl⟩

/-- The induced map of mapping spaces has fillers against all parameter inclusions. -/ def Extension (i : Hom A D) (Z : Space.{1} 1) :=
  ∀ {T : Space.{0} 0} (U : Part T) (a : Hom (Param D U.obj) Z) (b : Hom (Param A T) Z),
    (tensorMap i U.obj).comp a = (face A U).comp b →
    ∃ w : Hom (Param D T) Z, (face D U).comp w = a ∧ (tensorMap i T).comp w = b

/-- The injective fibrancy, spine and walking-isomorphism tests for a complete Segal space. -/ def Target (Z : Space.{1} 1) :=
  (∀ {B : Space.{0} 1} (U : Part B) (j : Fin 2) (a : Hom (tube U j).obj Z),
    ∃ v : Hom (cylinder B) Z, (incl _).comp v = a) ∧
  (∀ m, Extension (incl (spine m)) Z) ∧ Extension (incl origin) Z

/-- The edge extends to a map from the walking isomorphism. -/ def Coherent (Z : Space.{1} 1) (x : Z.pt (1,()) 0) :=
  ∃ g : Hom walking Z, g.app (p := (1,())) (k := 0) id = x

/-- Every parameter vertex carries weak source arrows to coherently invertible edges. -/ def Valid (g : Hom (Param (ordinary C) T) Z) :=
  ∀ x : Chain C 1, C.weak (x.arrow (Fin.le_last (Fin.last 0).castSucc)) →
    ∀ t : T.pt () 0, Coherent Z (g.app (x,t))

/-- A simultaneous extension along i agreeing with the specified map on the smaller parameter. -/ def Along {A : Space.{1} 1} (i : Hom (ordinary C) A)
    (U : Part T) (a : Hom (Param A U.obj) Z) (b : Hom (Param (ordinary C) T) Z) :=
  ∃ w : Hom (Param A T) Z, (face A U).comp w = a ∧ (tensorMap i T).comp w = b

/-- Extension to the relative nerve with prescribed parameter boundary is equivalent to inverting the weak arrows. -/
theorem grid_lifting (h : Ids C) (d : Target Z) (U : Part T)
    (a : Hom (Param (nerve C) U.obj) Z) (b : Hom (Param (ordinary C) T) Z)
    (e : (tensorMap (includeNerve h) U.obj).comp a = (face _ U).comp b) :
    Along (includeNerve h) U a b ↔ Valid b := by sorry

/-- The same extension criterion holds after passing to a complete Segal reflection. -/
theorem reflected_lifting {A : Space.{1} 1} (j : Hom (nerve C) A) (p : Extension j Z)
    (h : Ids C) (d : Target Z) (U : Part T)
    (a : Hom (Param A U.obj) Z) (b : Hom (Param (ordinary C) T) Z)
    (e : (tensorMap ((includeNerve h).comp j) U.obj).comp a = (face _ U).comp b) :
    Along ((includeNerve h).comp j) U a b ↔ Valid b := by sorry

end Universal

end MG

end
end WeakUnits.Rezk.Kan
