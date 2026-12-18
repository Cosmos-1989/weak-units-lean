module
public import Std
@[expose] public section
/-! # A functorial construction of fillers in simplicial presheaves

The indexing category is small and has a specified terminal object.
The family of monomorphisms is small, with no bound on the number
of simplices in a domain. The last clause tests the unit on every
simplicial mapping space on which all generating tests lift. -/
namespace WeakUnits.Pasting
/-- A map [m] → [n]. Repetition, skipped vertices and constant maps are allowed. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k l : Nat}
/-- The identity ordinal map. -/
def ident (m : Nat) : Arrow m m where
  atV i _ := i
  bound _ hi := hi
  mono _ _ _ _ h := h
/-- Composition in traversal order. -/
def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)
end Arrow
/-- A simplicial set with all its operators. -/
structure Simp where
  obj : Nat → Type
  act : ∀ {k m}, Arrow k m → obj m → obj k
  ident : ∀ {m} (x : obj m), act (Arrow.ident m) x = x
  comp : ∀ {k m n} (f : Arrow k m) (g : Arrow m n) (x : obj n),
    act f (act g x) = act (f.comp g) x
/-- A map of simplicial sets. -/
structure Map (X Y : Simp) where
  app : ∀ {m}, X.obj m → Y.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m), app (X.act f x) = Y.act f (app x)
/-- A simplicial subset. -/
structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y : Simp} {A B C : Sub X}
/-- Inclusion of simplicial subsets. -/
def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
/-- Maps defined on a subobject, written in ambient coordinates. -/
structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x),
    val (X.act f x) (A.stable f h) = Z.act f (val x h)
variable {X Y K L P D : Simp} {A B C : Sub X} {U V : Sub Y}
/-- Postcomposition with a simplicial map. -/
def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L where
  val x h := p.app (f.val x h)
  natural b x h := by rw [f.natural, p.natural]
/-- Restriction to a smaller subobject. -/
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
def Pre.tensor (X : Pre C) (K : Simp) : Pre C where
  obj x := times (X.obj x) K
  act f := ⟨fun t => ((X.act f).app t.1,t.2),fun u t => Prod.ext ((X.act f).natural u t.1) rfl⟩
  ident t := Prod.ext (X.ident t.1) rfl
  comp f g t := Prod.ext (X.comp f g t.1) rfl
variable {X Y Z T : Pre C} {K L : Simp} {m n : Nat}
def Transform.id (X : Pre C) : Transform X X := ⟨fun x => Pasting.identity (X.obj x),fun _ _ => rfl⟩
def Transform.thenMap {F G K : Pre C} (a : Transform F G) (b : Transform G K) :
    Transform F K where
  val x := (a.val x).thenMap (b.val x)
  natural := by
    intro x y n f t
    exact (congrArg (fun z => (b.val x).app z) (a.natural f t)).trans (b.natural f _)
namespace Site
def simplexMap (f : Arrow m n) : Map (simplex m) (simplex n) :=
  ⟨fun g => g.comp f,fun _ _ => rfl⟩
end Site
open Site
def Pre.vary (X : Pre C) (a : Map K L) : Transform (X.tensor K) (X.tensor L) where
  val _ := ⟨fun t => (t.1,a.app t.2),fun u t => Prod.ext rfl (a.natural u t.2)⟩
  natural _ _ := rfl

def Transform.tensor (a : Transform X Y) (K : Simp) : Transform (X.tensor K) (Y.tensor K) where
  val x := ⟨fun t => ((a.val x).app t.1,t.2),fun u t => Prod.ext ((a.val x).natural u t.1) rfl⟩
  natural f t := Prod.ext (a.natural f t.1) rfl

def Pre.maps (X Y : Pre C) : Simp where
  obj n := Transform (X.tensor (Pasting.simplex n)) Y
  act u t := (X.vary (simplexMap u)).thenMap t
  ident _ := rfl
  comp _ _ _ := rfl

def Transform.into (a : Transform X Y) (T : Pre C) : Map (Y.maps T) (X.maps T) :=
  ⟨fun t => (a.tensor _).thenMap t,fun _ _ => rfl⟩
namespace SmallObject
def Mono (a : Transform X Y) : Prop := ∀ x n, Function.Injective (@(a.val x).app n)

structure Test (C : Cat) where
  src : Pre C
  dst : Pre C
  inc : Transform src dst
  mono : Mono inc

def Lifts (i : Transform X Y) (p : Transform Z T) : Prop :=
  ∀ (f : Transform X Z) (g : Transform Y T), f.thenMap p = i.thenMap g →
    ∃ w : Transform Y Z, i.thenMap w = f ∧ w.thenMap p = g
variable {I : Type}
/-- A functorial small-object construction with prescribed fillers,
natural in the initial diagram, and its enriched lifting property. -/
theorem functorial (J : I → Test C) :
    ∃ (R : Pre C → Pre C)
      (r : ∀ {X Y}, Transform X Y → Transform (R X) (R Y))
      (e : ∀ X, Transform X (R X))
      (s : ∀ {X} (i : I), Transform (J i).src (R X) → Transform (J i).dst (R X)),
      (∀ X, r (Transform.id X) = Transform.id (R X)) ∧
      (∀ {X Y Z} (f : Transform X Y) (g : Transform Y Z), r (f.thenMap g) = (r f).thenMap (r g)) ∧
      (∀ {X Y} (f : Transform X Y), (e X).thenMap (r f) = f.thenMap (e Y)) ∧
      (∀ X, Mono (e X)) ∧
      (∀ X i (a : Transform (J i).src (R X)), (J i).inc.thenMap (s i a) = a) ∧
      (∀ {X Y} (f : Transform X Y) i (a : Transform (J i).src (R X)),
        (s i a).thenMap (r f) = s i (a.thenMap (r f))) ∧
      (∀ X {Y Z} (p : Transform Y Z), (∀ i, Lifts (J i).inc p) → Lifts (e X) p) ∧
      (∀ X T, (∀ i, Pasting.TrivialFibration ((J i).inc.into T)) →
        Pasting.TrivialFibration ((e X).into T)) := by sorry
end SmallObject
end WeakUnits.Theta
