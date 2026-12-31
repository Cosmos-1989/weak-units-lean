module
public import Std

@[expose] public section

/-!
# The proper-part test with explicit vertical fibrancy

For the core and the union of proper parts the membership tests refer only
to maps of shapes. This avoids choosing active-inert factorizations in the
statement.
-/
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
/-- Precomposition with a map taking U into A. -/
def PartialMap.pull (f : PartialMap A K) (g : Map Y X)
    (h : ∀ {m} (y : Y.obj m), U.has y → A.has (g.app y)) : PartialMap U K where
  val y e := f.val (g.app y) (h y e)
  natural b y hy := by
    have step (z) (hz : A.has z) (e : z = X.act b (g.app y)) :
        f.val z hz = K.act b (f.val (g.app y) (h y hy)) := by
      subst z
      exact f.natural b _ _
    exact step _ (h _ (U.stable b hy)) (g.natural b y)
/-- Restriction to a smaller subobject. -/
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
namespace Cylinder
/-- The constant simplex at endpoint i of the unit interval. -/
def const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
end Cylinder
/-- A strong deformation retraction of simplicial sets restricting to
the given subobjects. The homotopy is parameterized by the whole
simplicial interval and fixes the injection at every time. -/
structure Retract {W Y : Simp} (V : Sub Y) (B : Sub W) (i : Map Y W) where
  into : ∀ {n} (y : Y.obj n), V.has y → B.has (i.app y)
  back : Map W Y
  land : ∀ {n} (x : W.obj n), B.has x → V.has (back.app x)
  ret : ∀ {n} (y : Y.obj n), back.app (i.app y) = y
  deform : ∀ {n}, W.obj n → Arrow n 1 → W.obj n
  stay : ∀ {n} (x : W.obj n) (t : Arrow n 1), B.has x → B.has (deform x t)
  natural : ∀ {k n} (f : Arrow k n) (x : W.obj n) t,
    deform (W.act f x) (f.comp t) = W.act f (deform x t)
  start : ∀ {n} (x : W.obj n), deform x (Cylinder.const 0 n) = i.app (back.app x)
  finish : ∀ {n} (x : W.obj n), deform x (Cylinder.const 1 n) = x
  fixed : ∀ {n} (y : Y.obj n) (t : Arrow n 1), deform (i.app y) t = i.app y
end WeakUnits.Pasting

namespace WeakUnits.Theta
open WeakUnits.Pasting

/-- A small category of shapes with a chosen terminal point. -/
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

/-- The properties of active and inert maps used to attach proper parts.
The size counts the slots at all levels. Globes include the point. -/
structure Support (C : Cat) where
  active : ∀ {x y}, C.hom x y → Prop
  inert : ∀ {x y}, C.hom x y → Prop
  globe : C.Obj → Prop
  size : C.Obj → Nat
  active_id : ∀ x, active (C.unit x)
  inert_id : ∀ x, inert (C.unit x)
  active_mul : ∀ {x y z} {a : C.hom x y} {b : C.hom y z},
    active a → active b → active (C.mul a b)
  inert_mul : ∀ {x y z} {a : C.hom x y} {b : C.hom y z},
    inert a → inert b → inert (C.mul a b)
  inert_cancel : ∀ {x y z} {a : C.hom x y} {b : C.hom y z},
    inert b → inert (C.mul a b) → inert a
  mono : ∀ {x y z} {b : C.hom y z}, inert b → ∀ {a a' : C.hom x y},
    C.mul a b = C.mul a' b → a = a'
  factor : ∀ {x z} (f : C.hom x z), ∃ (y : C.Obj) (a : C.hom x y) (b : C.hom y z),
    active a ∧ inert b ∧ C.mul a b = f
  lift : ∀ {x y z t} {a : C.hom x y} {b : C.hom z t}, active a → inert b →
    ∀ {f : C.hom x z} {g : C.hom y t}, C.mul f b = C.mul a g →
      ∃ d, C.mul a d = f ∧ C.mul d b = g
  subglobe : ∀ {x y} {b : C.hom x y}, inert b → globe y → globe x
  le : ∀ {x y} {b : C.hom x y}, inert b → size x ≤ size y
  rigid : ∀ {x y} {b : C.hom x y}, inert b → size x = size y → x = y ∧ HEq b (C.unit x)

/-- Simplicial presheaves on an arbitrary category of shapes. -/
structure Pre (C : Cat) where
  obj : C.Obj → Simp
  act : ∀ {x y}, C.hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (t : (obj z).obj n),
    (act f).app ((act g).app t) = (act (C.mul f g)).app t

end WeakUnits.Theta

namespace WeakUnits.Theta.Site

/-- A contravariant diagram of sets. -/
structure SetPre (C : Cat) where
  obj : C.Obj → Type
  res : ∀ {x y}, C.hom x y → obj y → obj x
  ident : ∀ {x} (t : obj x), res (C.unit x) t = t
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z) (t : obj z),
    res f (res g t) = res (C.mul f g) t

variable {C : Cat} {X Y K L : SetPre C}

/-- Yoneda presheaf at a shape. -/
def yo {C : Cat} (x : C.Obj) : SetPre C where
  obj y := C.hom y x
  res := C.mul
  ident := C.left
  comp f g t := (C.assoc f g t).symm

/-- A map of set-valued presheaves. -/
structure NatMap (X Y : SetPre C) where
  app : ∀ {x}, X.obj x → Y.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y), app (X.res f s) = Y.res f (app s)

/-- A family of sections closed under restriction. -/
structure Part (X : SetPre C) where
  has : ∀ {x}, X.obj x → Prop
  stable : ∀ {x y} (f : C.hom x y) {s : X.obj y}, has s → has (X.res f s)

/-- The entire presheaf as a subpresheaf. -/
def full (X : SetPre C) : Part X := ⟨fun _ => True, fun _ _ _ => trivial⟩

/-- Inclusion of subpresheaves. -/
def Below (A B : Part X) : Prop := ∀ {x} (s : X.obj x), A.has s → B.has s

variable {A B D : Part X}

/-- A natural labelling on a specified subpresheaf. -/
structure Label (A : Part X) (K : SetPre C) where
  val : ∀ {x} (s : X.obj x), A.has s → K.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y) (h : A.has s),
    val (X.res f s) (A.stable f h) = K.res f (val s h)

namespace Label

/-- Apply a natural map to each label. -/
def post (a : Label A K) (p : NatMap K L) : Label A L where
  val x h := p.app (a.val x h)
  natural f x h := by rw [a.natural,p.natural]

/-- Restrict a labelling to a smaller domain. -/
def restr (b : Label B K) (h : Below A B) : Label A K where
  val x e := b.val x (h x e)
  natural f x e := b.natural f _ (h x e)

end Label

/-- Restricting on the horizontal side gives the diagonal filler condition. -/
def Lifts (p : NatMap K L) (h : Below A B) : Prop :=
  ∀ (a : Label A K) (b : Label B L), a.post p = b.restr h →
    ∃ s : Label B K, s.restr h = a ∧ s.post p = b

variable {Y₀ : Pasting.Simp} {U V : Pasting.Sub Y₀}

/-- Maps from a fixed simplicial subset into each value of T. -/
def power (T : Pre C) (V : Pasting.Sub Y₀) : SetPre C where
  obj x := Pasting.PartialMap V (T.obj x)
  res f s := s.post (T.act f)
  ident _ := Pasting.PartialMap.ext fun _ _ => T.ident _
  comp f g _ := Pasting.PartialMap.ext fun _ _ => T.comp f g _

/-- Restrict the simplicial parameter of a family. -/
def test (T : Pre C) (u : Pasting.Below U V) : NatMap (power T V) (power T U) where
  app s := Pasting.PartialMap.restr s u
  natural _ _ := rfl

/-- The inclusion A ⊆ B induces a trivial fibration on maps into T. -/
def Exact (T : Pre C) (A B : Part X) : Prop :=
  ∃ h : Below A B, ∀ {Y : Pasting.Simp} {U V : Pasting.Sub Y} (u : Pasting.Below U V),
    Lifts (test T u) h

/-- Restriction along the inclusion in a vertical strong deformation retraction. -/
def along (T : Pre C) {Y W : Pasting.Simp} {V : Pasting.Sub Y} {B : Pasting.Sub W}
    {i : Pasting.Map Y W} (R : Pasting.Retract V B i) :
    NatMap (power T B) (power T V) where
  app z := Pasting.PartialMap.pull z i R.into
  natural _ _ := rfl

/-- The lifting property of an injectively fibrant target against all
vertical strong deformation retract inclusions and horizontal inclusions. -/
def LiftsRetracts (T : Pre C) : Prop :=
  ∀ {Y W : Pasting.Simp} {V : Pasting.Sub Y} {B : Pasting.Sub W}
    {i : Pasting.Map Y W} (R : Pasting.Retract V B i),
    ∀ {X : SetPre C} {A D : Part X} (h : Below A D), Lifts (along T R) h

end WeakUnits.Theta.Site

namespace WeakUnits.Theta.Support
open Site
variable {C : Cat}

/-- Lemma 5.1. For any nonglobe, the inclusion of all nonactive maps
into its representable passes every vertical lifting test into a fibrant
Segal object. The core consists of maps factoring through inert globes. -/
theorem proper_test (S : Support C) (T : Pre C) (fib : LiftsRetracts T)
    (loc : ∀ (z : C.Obj) (A : Part (yo (C := C) z)),
      (∀ {x : C.Obj} (f : C.hom x z), A.has f ↔
        ∃ (y : C.Obj) (a : C.hom x y) (b : C.hom y z), S.globe y ∧ S.inert b ∧ C.mul a b = f) →
          Exact T A (full _))
    (z : C.Obj) (ng : ¬ S.globe z) (J : Part (yo (C := C) z))
    (hj : ∀ {x : C.Obj} (f : C.hom x z), J.has f ↔ ¬ S.active f) :
    Exact T J (full _) := by sorry

end WeakUnits.Theta.Support
