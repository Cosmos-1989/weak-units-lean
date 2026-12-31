module
public import Std
@[expose] public section
/-! # Functorial fillers and diagonal lifting in simplicial presheaves

The indexing category is small and has a specified terminal object.
The family of monomorphisms is small, with no bound on the number
of simplices in a domain. The last clause tests the unit on every
simplicial mapping space on which all generating tests lift. The second result tests a bisimplicial
map by a horizontal row and a vertical lifting property. The third
compares the zero column with the diagonal by mapping into arbitrary
Kan complexes. -/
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
/-- Every square against the given inclusion has a diagonal filler. -/ def Lifts (p : Map K L) (h : Below A B) : Prop :=
  ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b
/-- The right lifting property against all inclusions of simplicial subsets. -/ def TrivialFibration {X Y : Simp} (p : Map X Y) :=
  ∀ {Z : Simp} {U V : Sub Z} (u : Below U V), Lifts p u
/-- Postcompose a simplicial map. -/ def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
/-- The identity simplicial map. -/ def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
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
variable {X Y Z T : Pre C} {K L : Simp} {m n : Nat}
/-- The identity transformation of a presheaf. -/
def Transform.id (X : Pre C) : Transform X X := ⟨fun x => Pasting.identity (X.obj x),fun _ _ => rfl⟩
/-- Composition of presheaf maps. -/ def Transform.thenMap {F G K : Pre C} (a : Transform F G) (b : Transform G K) :
    Transform F K where
  val x := (a.val x).thenMap (b.val x)
  natural := by
    intro x y n f t
    exact (congrArg (fun z => (b.val x).app z) (a.natural f t)).trans (b.natural f _)
namespace Site
/-- The simplicial map of standard simplices induced by an ordinal map. -/
def simplexMap (f : Arrow m n) : Map (simplex m) (simplex n) :=
  ⟨fun g => g.comp f,fun _ _ => rfl⟩
end Site
open Site
/-- Change the parameter in a tensored presheaf. -/
def Pre.vary (X : Pre C) (a : Map K L) : Transform (X.tensor K) (X.tensor L) where
  val _ := ⟨fun t => (t.1,a.app t.2),fun u t => Prod.ext rfl (a.natural u t.2)⟩
  natural _ _ := rfl

/-- Extend a transformation by the identity on the parameter. -/
def Transform.tensor (a : Transform X Y) (K : Simp) : Transform (X.tensor K) (Y.tensor K) where
  val x := ⟨fun t => ((a.val x).app t.1,t.2),fun u t => Prod.ext ((a.val x).natural u t.1) rfl⟩
  natural f t := Prod.ext (a.natural f t.1) rfl

/-- The simplicial mapping space of presheaves. -/ def Pre.maps (X Y : Pre C) : Simp where
  obj n := Transform (X.tensor (Pasting.simplex n)) Y
  act u t := (X.vary (simplexMap u)).thenMap t
  ident _ := rfl
  comp _ _ _ := rfl

/-- Precompose a family of maps with the transformation. -/
def Transform.into (a : Transform X Y) (T : Pre C) : Map (Y.maps T) (X.maps T) :=
  ⟨fun t => (a.tensor _).thenMap t,fun _ _ => rfl⟩
namespace SmallObject
/-- Injectivity in every simplicial degree at every shape. -/
def Mono (a : Transform X Y) : Prop := ∀ x n, Function.Injective (@(a.val x).app n)

/-- A specified monomorphism of simplicial presheaves. -/ structure Test (C : Cat) where
  src : Pre C
  dst : Pre C
  inc : Transform src dst
  mono : Mono inc

/-- Every commuting square against i admits a natural diagonal. -/ def Lifts (i : Transform X Y) (p : Transform Z T) : Prop :=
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
namespace WeakUnits.Pasting
open Theta (times)
variable {K L X Y Z A B : Simp} {n m k : Nat}
namespace Arrow
/-- The vertex function determines an ordinal map. -/
theorem ext {m n : Nat} {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun i => funext (e i)
  rfl
end Arrow
/-- The map selecting one vertex of an ordinal. -/ def Arrow.pick {n} (i : Fin (n+1)) : Arrow 0 n :=
  ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => Nat.le_refl _⟩
/-- The unique ordinal map to [0]. -/ def Arrow.drop (n) : Arrow n 0 :=
  ⟨fun _ _ => 0,fun _ _ => Nat.le_refl 0,fun _ _ _ _ _ => Nat.le_refl _⟩
/-- All simplices of X. -/ def full (X : Simp) : Sub X where
  has _ := True
  stable _ _ _ := trivial
/-- The simplicial mapping space with n-simplices the maps out of X × Δ[n]. -/ def functions (X Y : Simp) : Simp where
  obj n := Map (times X (simplex n)) Y
  act u p :=
    { app := fun t => p.app (t.1,t.2.comp u)
      natural := fun v t => p.natural v (t.1,t.2.comp u) }
  ident _ := rfl
  comp _ _ _ := rfl
namespace Functions
/-- Precompose by a and postcompose by b on mapping spaces. -/
def change (a : Map X Y) (b : Map A B) : Map (functions Y A) (functions X B) where
  app t :=
    { app := fun x => b.app (t.app (a.app x.1,x.2))
      natural := fun u x =>
        (congrArg (fun y => b.app (t.app (y,u.comp x.2))) (a.natural u x.1)).trans
          ((congrArg b.app (t.natural u (a.app x.1,x.2))).trans (b.natural u _)) }
  natural _ _ := rfl
/-- Restriction of a mapping space along the domain map. -/ def pre (a : Map X Y) (A) := change a (identity A)
end Functions
namespace Horn
/-- The ordinal map avoids vertex j. -/ def misses (v : Arrow m n) (j : Nat) := ∀ a ha, v.atV a ha ≠ j
/-- The union of all faces except the face opposite vertex i. -/ def horn (n i : Nat) : Sub (simplex n) where
  has v := ∃ j, j ≤ n ∧ j ≠ i ∧ misses v j
  stable u _ h := by
    obtain ⟨j,g,l,f⟩ := h
    exact ⟨j,g,l,fun a ha => f _ (u.bound a ha)⟩
/-- The horn inclusion into the standard simplex. -/
theorem includeHorn (n i : Nat) : Below (horn n i) (full _) := fun _ _ => trivial
end Horn
end WeakUnits.Pasting
namespace WeakUnits.Theta
open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}
/-- The category of nonempty finite ordinals. -/ abbrev delta : Cat where
  Obj := Nat
  hom := Arrow
  unit := Arrow.ident
  mul f g := f.comp g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  pt := 0
  last := Arrow.drop
  unique f := Arrow.ext fun i h => Nat.eq_zero_of_le_zero (f.bound i h)
variable {X Y Z : Pre delta}
/-- Hold the inner degree fixed and vary the outer one. -/ def row (X : Pre delta) (m : Nat) : Simp where
  obj n := (X.obj n).obj m
  act u t := (X.act u).app t
  ident t := X.ident t
  comp u v t := X.comp u v t
/-- The induced map at a fixed inner degree. -/ def rowMap (f : Transform X Y) (m : Nat) : Map (row X m) (row Y m) where
  app t := (f.val _).app t
  natural u t := f.natural u t
/-- Restrict in both simplicial directions. -/ def read (X : Pre delta) (u : Arrow a m) (v : Arrow b n) (t : (X.obj m).obj n) :
    (X.obj a).obj b :=
  (X.obj a).act v ((X.act u).app t)
/-- Simultaneous identity restriction fixes every simplex. -/
theorem read_id (t : (X.obj m).obj n) :
    read X (Arrow.ident m) (Arrow.ident n) t = t :=
  ((X.obj m).ident _).trans (X.ident t)
/-- Simultaneous restriction respects composition. -/
theorem read_comp (X : Pre delta) (u : Arrow a k) (v : Arrow b l)
    (r : Arrow k m) (s : Arrow l n) (t : (X.obj m).obj n) :
    read X u v (read X r s t) = read X (u.comp r) (v.comp s) t := by
  unfold read
  rw [(X.act u).natural,(X.obj a).comp,X.comp u r t]
/-- Restriction commutes with a natural map. -/
theorem read_map (f : Transform X Y) (u : Arrow a m) (v : Arrow b n) (t : (X.obj m).obj n) :
    (f.val a).app (read X u v t) = read Y u v ((f.val m).app t) := by
  unfold read
  rw [(f.val a).natural,f.natural u t]
/-- The diagonal simplicial set of a bisimplicial set. -/ def diag (X : Pre delta) : Simp where
  obj n := (X.obj n).obj n
  act u t := read X u u t
  ident t := read_id t
  comp u v t := read_comp X u u v v t
/-- The induced map of diagonal simplicial sets. -/ def diagMap (f : Transform X Y) : Map (diag X) (diag Y) where
  app t := (f.val _).app t
  natural u t := read_map f u u t
/-- Every horn in positive degree has a filler. -/
def Tests (Z : Simp) := ∀ n i, 0 < n → i ≤ n → ∀ a : PartialMap (Horn.horn n i) Z,
  ∃ b : PartialMap (Pasting.full (simplex n)) Z, b.restr (Horn.includeHorn n i) = a
/-- The right lifting property against monomorphisms tested levelwise by maps into Kan complexes. -/
def Vertical (f : Transform X Y) :=
  ∀ {U V : Pre delta} (i : Transform U V), SmallObject.Mono i →
    (∀ x Z, Tests Z → TrivialFibration (Functions.pre (i.val x) Z)) → SmallObject.Lifts i f
/-- Transfer of a horizontal lifting property to the diagonal. -/
theorem checked_diagonal {f : Transform X Y} (k : Vertical f)
    {S : Pasting.Sub (simplex n)} {j : Pasting.Below S (Pasting.full _)}
    (h : Pasting.Lifts (rowMap f n) j) : Pasting.Lifts (diagMap f) j := by sorry
/-- Every map on the zero column into a Kan complex extends over the
diagonal, with the full lifting property, when every initial evaluation
is a trivial fibration. The diagram need not be injectively fibrant. -/
theorem diagonal_descent (X : Pre delta)
    (h : ∀ m : Nat, TrivialFibration (X.act (Arrow.pick (n := m) 0)))
    (i : Map (X.obj 0) (diag X))
    (e : ∀ {n} (x : (X.obj 0).obj n), i.app x = (X.act (Arrow.drop n)).app x)
    (Z : Simp) (l : Tests Z) : TrivialFibration (Functions.pre i Z) := by sorry
end Bisimplex
end WeakUnits.Theta
