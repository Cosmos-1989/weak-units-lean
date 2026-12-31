module
public import Std
@[expose] public section
/-! # Restriction to selected diagrams
The base has a wide subcategory of allowed operators. A subfamily
of the discrete target, stable under these operators, defines a pullback
of simplicial diagrams. We test its universal property and the lifting
property of the projection. A reduced factorization hypothesis
also gives a left Kan extension preserving monomorphisms. We represent
simultaneous paths from marked images to degeneracies. -/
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
/-- Partial maps agree if they agree simplex by simplex. -/
theorem PartialMap.ext {f g : PartialMap A Z}
    (e : ∀ {m} (x : X.obj m) (h : A.has x), f.val x h = g.val x h) : f = g := by
  cases f; cases g; dsimp at e
  cases funext fun m => funext fun x => funext (@e m x)
  rfl
variable {X Y K L P D : Simp} {A B C : Sub X} {U V : Sub Y}
/-- Postcomposition with a simplicial map. -/
def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L where
  val x h := p.app (f.val x h)
  natural b x h := by rw [f.natural, p.natural]
/-- Restriction to a smaller subobject. -/
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
/-- Every square against the given inclusion has a diagonal filler. -/ def Lifts (p : Map K L) (h : Below A B) : Prop :=
  ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b
/-- The right lifting property against all inclusions of simplicial subsets. -/ def TrivialFibration {X Y : Simp} (p : Map X Y) :=
  ∀ {Z : Simp} {U V : Sub Z} (u : Below U V), Lifts p u
/-- The constant simplicial set on D. -/ def discrete (D : Type) : Simp where
  obj _ := D
  act _ := id
  ident _ := rfl
  comp _ _ _ := rfl
/-- Postcompose a simplicial map. -/ def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
/-- The unique ordinal map to [0]. -/ def Arrow.drop (n) : Arrow n 0 :=
  ⟨fun _ _ => 0,fun _ _ => Nat.le_refl 0,fun _ _ _ _ _ => Nat.le_refl _⟩
/-- The constant n-simplex at a vertex. -/ def Simp.constant (X : Simp) (x : X.obj 0) (n : Nat) : X.obj n := X.act (Arrow.drop n) x
/-- A constant simplex of the interval. -/ def Cylinder.const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
/-- The representable simplicial set Δ[n]. -/ def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
end WeakUnits.Pasting
namespace WeakUnits.Theta
open WeakUnits.Pasting
/-- A small category of shapes with a chosen terminal point. -/ structure Cat where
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
/-- A contravariant diagram of simplicial sets on the category of shapes. -/ structure Pre (C : Cat) where
  obj : C.Obj → Simp
  act : ∀ {x y}, C.hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (t : (obj z).obj n),
    (act f).app ((act g).app t) = (act (C.mul f g)).app t
variable {C : Cat}
/-- A natural transformation of simplicial presheaves. -/ structure Transform (F G : Pre C) where
  val : ∀ x, Map (F.obj x) (G.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (t : (F.obj y).obj n),
    (val x).app ((F.act f).app t) = (G.act f).app ((val y).app t)

/-- Cartesian product of simplicial sets. -/ def times (K L : Simp) : Simp where
  obj n := K.obj n × L.obj n
  act u t := (K.act u t.1,L.act u t.2)
  ident t := Prod.ext (K.ident t.1) (L.ident t.2)
  comp u v t := Prod.ext (K.comp u v t.1) (L.comp u v t.2)
/-- Pointwise product of a presheaf with the parameter K. -/ def Pre.tensor (X : Pre C) (K : Simp) : Pre C where
  obj x := times (X.obj x) K
  act f := ⟨fun t => ((X.act f).app t.1,t.2),fun u t => Prod.ext ((X.act f).natural u t.1) rfl⟩
  ident t := Prod.ext (X.ident t.1) rfl
  comp f g t := Prod.ext (X.comp f g t.1) rfl
/-- A specified collection of maps from higher to lower shapes. -/ structure Collapses (C : Cat) where
  kind : Type
  upper : kind → C.Obj
  lower : kind → C.Obj
  arrow : ∀ i, C.hom (upper i) (lower i)
end WeakUnits.Theta
namespace WeakUnits.Theta.Site
/-- A contravariant diagram of sets. -/ structure SetPre (C : Cat) where
  obj : C.Obj → Type
  res : ∀ {x y}, C.hom x y → obj y → obj x
  ident : ∀ {x} (t : obj x), res (C.unit x) t = t
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z) (t : obj z),
    res f (res g t) = res (C.mul f g) t
end WeakUnits.Theta.Site

namespace WeakUnits.Theta
open Site
variable {C : Cat}
/-- A presheaf of sets as a diagram of discrete simplicial sets. -/ def Site.SetPre.const (K : SetPre C) : Pre C where
  obj x := ⟨fun _ => K.obj x,fun _ => id,fun _ => rfl,fun _ _ _ => rfl⟩
  act f := ⟨K.res f,fun _ _ => rfl⟩
  ident := K.ident
  comp := K.comp

namespace Positive
open Pasting (Simp Map PartialMap TrivialFibration)
/-- A subcategory with the same objects, specified by its allowed arrows. -/ structure Wide (C : Cat) where
  has : ∀ {x y}, C.hom x y → Prop
  unit : ∀ x, has (C.unit x)
  comp : ∀ {x y z} {f : C.hom x y} {g : C.hom y z}, has f → has g → has (C.mul f g)

variable {x y : C.Obj}
variable {W : Wide C} {K : SetPre C} {T : Pre C}

/-- A simplicial presheaf on the indicated wide subcategory. -/ structure Space (W : Wide C) where
  obj : C.Obj → Simp
  act : ∀ {x y} (f : C.hom x y), W.has f → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x) (W.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (u : W.has f) (v : W.has g)
    (t : (obj z).obj n), (act f u).app ((act g v).app t) = (act (C.mul f g) (W.comp u v)).app t

/-- A natural transformation on the wide subcategory. -/ structure Mor (P Q : Space W) where
  val : ∀ x, Map (P.obj x) (Q.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (h : W.has f) (t : (P.obj y).obj n),
    (val x).app ((P.act f h).app t) = (Q.act f h).app ((val y).app t)

variable {P Q R : Space W}

/-- Compose two natural transformations. -/ def Mor.seq (a : Mor P Q) (b : Mor Q R) : Mor P R where
  val x := (a.val x).thenMap (b.val x)
  natural f h t := by simp only [Pasting.Map.thenMap,a.natural,b.natural]

/-- Forget the action of arrows outside the wide subcategory. -/ def restrict (W : Wide C) (T : Pre C) : Space W where
  obj := T.obj
  act f _ := T.act f
  ident := T.ident
  comp f g _ _ := T.comp f g

/-- Restrict a transformation to the wide subcategory. -/ def arrow (W : Wide C) {T' : Pre C} (a : Transform T T') :
    Mor (restrict W T) (restrict W T') where
  val := a.val
  natural f _ t := a.natural f t

/-- A choice of presheaf sections closed under the allowed restrictions. -/
structure Selection (W : Wide C) (K : SetPre C) where
  has : ∀ {x}, K.obj x → Prop
  res : ∀ {x y} (f : C.hom x y), W.has f → ∀ (t : K.obj y), has t → has (K.res f t)

namespace Selection
variable (A : Selection W K)

/-- The selected sections at x. -/ def Grid (x : C.Obj) := { t : K.obj x // A.has t }

/-- Restriction of a selected section. -/ def along (f : C.hom x y) (u : W.has f) (t : A.Grid y) : A.Grid x :=
  ⟨K.res f t.val,A.res f u _ t.property⟩

/-- The selected presheaf with discrete values. -/ def discrete : Space W where
  obj x := Pasting.discrete (A.Grid x)
  act f u := ⟨A.along f u, fun _ _ => rfl⟩
  ident t := Subtype.ext (K.ident t.val)
  comp f g _ _ t := Subtype.ext (K.comp f g t.val)

/-- Include the selected sections among all sections. -/ def inclusion : Mor A.discrete (restrict W K.const) where
  val _ := ⟨fun t => t.val,fun _ _ => rfl⟩
  natural _ _ _ := rfl

variable (A : Selection W K) (q : Transform T K.const)

/-- The simplicial subset over the selected sections at x. -/ def above (x : C.Obj) : Simp where
  obj m := {t : (T.obj x).obj m // A.has ((q.val x).app t)}
  act b t := ⟨(T.obj x).act b t.val, by rw [(q.val x).natural]; exact t.property⟩
  ident t := Subtype.ext ((T.obj x).ident t.val)
  comp b c t := Subtype.ext ((T.obj x).comp b c t.val)

/-- Restrict a simplex lying over a selected section. -/ def aboveMap (f : C.hom x y) (u : W.has f) : Map (A.above q y) (A.above q x) where
  app t := ⟨(T.act f).app t.val, by rw [q.natural]; exact A.res f u _ t.property⟩
  natural b t := Subtype.ext ((T.act f).natural b t.val)

/-- The inverse image of the selection on the wide subcategory. -/ def preimage : Space W where
  obj := A.above q
  act := A.aboveMap q
  ident t := Subtype.ext (T.ident t.val)
  comp f g _ _ t := Subtype.ext (T.comp f g t.val)

/-- Projection to the original simplicial presheaf on the selected arrows. -/ def fst : Mor (A.preimage q) (restrict W T) where
  val _ := ⟨fun t => t.val,fun _ _ => rfl⟩
  natural _ _ _ := rfl

/-- Projection to the discrete selection. -/ def snd : Mor (A.preimage q) A.discrete where
  val x := ⟨fun t => ⟨(q.val x).app t.val,t.property⟩,
    fun b t => Subtype.ext ((q.val x).natural b t.val)⟩
  natural f _ t := Subtype.ext (q.natural f t.val)

/-- Compatible maps to the two factors give a unique map to the inverse image. -/
theorem universal {P : Space W} (a : Mor P (restrict W T)) (b : Mor P A.discrete)
    (h : a.seq (arrow W q) = b.seq A.inclusion) :
    ∃ c : Mor P (A.preimage q), c.seq (A.fst q) = a ∧ c.seq (A.snd q) = b ∧
      ∀ d : Mor P (A.preimage q), d.seq (A.fst q) = a → d = c := by sorry

/-- The projection to selected sections inherits the trivial fibration property. -/
theorem trivial (x : C.Obj) (p : TrivialFibration (q.val x)) :
    TrivialFibration ((A.snd q).val x) := by sorry
end Selection

/-- Skeletal form of an initial object in each component of a comma category. -/
structure Forms (W : Wide C) where
  reduced : ∀ {x y}, C.hom x y → Prop
  split : ∀ {x z} (f : C.hom x z), ∃ y, ∃ u : C.hom x y, ∃ v : C.hom y z,
    reduced u ∧ W.has v ∧ C.mul u v = f
  unique : ∀ {x y b z} {u : C.hom x y} {v : C.hom y z}
    {a : C.hom x b} {r : C.hom b z}, reduced u → W.has v → reduced a → W.has r →
    C.mul u v = C.mul a r → y = b ∧ HEq u a ∧ HEq v r

namespace Forms
/-- Left Kan extension along the specified wide inclusion exists and preserves monomorphisms. -/
theorem left_kan (H : Forms W) :
    ∃ (L : Space W → Pre C) (η : ∀ P, Mor P (restrict W (L P))),
      (∀ (P : Space W) (T : Pre C) (a : Mor P (restrict W T)),
        ∃ b : Transform (L P) T, (η P).seq (arrow W b) = a ∧
          ∀ c : Transform (L P) T, (η P).seq (arrow W c) = a → c = b) ∧
      (∀ (P Q : Space W) (a : Mor P Q),
        (∀ x n, Function.Injective (@(a.val x).app n)) →
          ∀ b : Transform (L P) (L Q), (η P).seq (arrow W b) = a.seq (η Q) →
            ∀ x n, Function.Injective (@(b.val x).app n)) := by sorry
end Forms

/-- Pointwise product with K on the wide subcategory. -/ def Space.tensor (P : Space W) (K : Simp) : Space W where
  obj x := times (P.obj x) K
  act f h := ⟨fun t => ((P.act f h).app t.1,t.2),
    fun u t => Prod.ext ((P.act f h).natural u t.1) rfl⟩
  ident t := Prod.ext (P.ident t.1) rfl
  comp f g h l t := Prod.ext (P.comp f g h l t.1) rfl
/-- Mark chosen vertices at the sources of the designated collapse arrows. -/
structure Marking (B : Collapses C) (P : Space W) where
  has : ∀ i, (P.obj (B.upper i)).obj 0 → Prop
namespace Marking
variable {B : Collapses C}
/-- The marked extension problem is equivalent to supplying homotopies into the images of the specified collapse maps. -/
theorem presentation (H : Forms W) (A : Marking B P) :
    ∃ (L : Pre C) (η : Mor P (restrict W L)), ∀ (K : Simp) (T : Pre C)
      (p : Mor (P.tensor K) (restrict W T)),
      (∃ q : Transform (L.tensor K) T, ∀ x n (u : (P.obj x).obj n) (s : K.obj n),
        (q.val x).app (m := n) ((η.val x).app u,s) = (p.val x).app (m := n) (u,s)) ↔
      ∀ i v, A.has i v → ∃ (b : Map K (T.obj (B.lower i)))
        (a : Map (times K (Pasting.simplex 1)) (T.obj (B.upper i))), ∀ n (s : K.obj n),
          (a.app (m := n) (s,Pasting.Cylinder.const 0 n) =
            (p.val (B.upper i)).app (m := n) ((P.obj _).constant v n,s)) ∧
          a.app (m := n) (s,Pasting.Cylinder.const 1 n) = (T.act (B.arrow i)).app (b.app s) := by sorry
end Marking
end Positive
end WeakUnits.Theta
