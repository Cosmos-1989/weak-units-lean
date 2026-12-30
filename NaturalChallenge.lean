module
public import Std
@[expose] public section
/-! # Natural lifts with prescribed boundary and base
Test every arrow of J, including identities. In the conclusion both
the family of sections and the relative parameter extensions are
natural in J. The target test asks for retractions of embeddings that
are simplicial homotopy equivalences at each pair of objects. -/
namespace WeakUnits
namespace Pasting
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k : Nat}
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
def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
structure Map (X Y : Simp) where
  app : ∀ {m}, X.obj m → Y.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m), app (X.act f x) = Y.act f (app x)
structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y K L : Simp} {A B : Sub X}
def full (X : Simp) : Sub X where
  has _ := True
  stable _ _ _ := trivial
def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x),
    val (X.act f x) (A.stable f h) = Z.act f (val x h)
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L where
  val x h := p.app (f.val x h)
  natural b x h := by rw [f.natural, p.natural]
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
namespace Cylinder
def const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
end Cylinder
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
end Pasting
open Pasting (Map Simp Arrow Sub PartialMap HEquiv)
namespace Ordinary
universe u v
structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : ∀ a, Hom a a
  mul : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  left : ∀ {a b} (f : Hom a b), mul (one a) f = f
  right : ∀ {a b} (f : Hom a b), mul f (one b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    mul (mul f g) h = mul f (mul g h)
end Ordinary
namespace Theta
def times (K L : Simp) : Simp where
  obj n := K.obj n × L.obj n
  act u t := (K.act u t.1,L.act u t.2)
  ident t := Prod.ext (K.ident t.1) (L.ident t.2)
  comp u v t := Prod.ext (K.comp u v t.1) (L.comp u v t.2)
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
variable {C : Cat}
structure Pre (C : Cat) where
  obj : C.Obj → Simp
  act : ∀ {x y}, C.hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (t : (obj z).obj n),
    (act f).app ((act g).app t) = (act (C.mul f g)).app t
structure Transform (F G : Pre C) where
  val : ∀ x, Map (F.obj x) (G.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (t : (F.obj y).obj n),
    (val x).app ((F.act f).app t) = (G.act f).app ((val y).app t)
namespace Site
structure SetPre (C : Cat) where
  obj : C.Obj → Type
  res : ∀ {x y}, C.hom x y → obj y → obj x
  ident : ∀ {x} (t : obj x), res (C.unit x) t = t
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z) (t : obj z),
    res f (res g t) = res (C.mul f g) t
variable {C : Cat} {X Y K L : SetPre C}
structure NatMap (X Y : SetPre C) where
  app : ∀ {x}, X.obj x → Y.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y), app (X.res f s) = Y.res f (app s)
def NatMap.seq (p : NatMap X K) (q : NatMap K L) : NatMap X L where
  app x := q.app (p.app x)
  natural f x := by rw [p.natural,q.natural]
theorem NatMap.ext {p q : NatMap X K} (e : ∀ {x} (s : X.obj x), p.app s = q.app s) : p = q := by
  cases p
  cases q
  cases funext fun x => funext (@e x)
  rfl
end Site
open Site
variable {X Y : Pre C} {m n : Nat}
def Pre.level (X : Pre C) (n : Nat) : SetPre C where
  obj x := (X.obj x).obj n
  res f := (X.act f).app
  ident := X.ident
  comp := X.comp
def Pre.operator (X : Pre C) (u : Pasting.Arrow m n) : NatMap (X.level n) (X.level m) :=
  ⟨fun {x} => (X.obj x).act u,fun f t => ((X.act f).natural u t).symm⟩
def Transform.level (a : Transform X Y) (n : Nat) : NatMap (X.level n) (Y.level n) :=
  ⟨fun {x} => (a.val x).app,a.natural⟩
end Theta
namespace Pasting
open Theta (times)
variable {X Y K L : Simp}
def functions (X Y : Simp) : Simp where
  obj n := Map (times X (simplex n)) Y
  act u p :=
    { app := fun t => p.app (t.1,t.2.comp u)
      natural := fun v t => p.natural v (t.1,t.2.comp u) }
  ident _ := rfl
  comp _ _ _ := rfl
namespace Fillers
variable {U : Sub K} {W : Sub L}
def wall (W : Sub L) (U : Sub K) : Sub (times L K) where
  has t := W.has t.1 ∨ U.has t.2
  stable v _ h := h.imp (W.stable v) (U.stable v)
theorem inc (U : Sub K) : Below U (full K) := fun _ _ => trivial
def Fixed (p : Map X Y) (l : PartialMap U X) (r : PartialMap (full K) Y)
    (a : PartialMap (wall W U) X) :=
  (∀ {m} (t : L.obj m) (s : K.obj m) h, a.val (t,s) (.inr h) = l.val s h) ∧
  ∀ {m} (z : (times L K).obj m) h, p.app (a.val z h) = r.val z.2 trivial
/-- All parameter inclusions, with the prescribed part kept constant. -/
def Extensible (p : Map X Y) (l : PartialMap U X) (r : PartialMap (full K) Y) : Prop :=
  ∀ {L : Simp} (W : Sub L) (a : PartialMap (wall W U) X), Fixed p l r a →
    ∃ q : PartialMap (full (times L K)) X, q.restr (inc _) = a ∧
      ∀ {m} (z : (times L K).obj m), p.app (q.val z trivial) = r.val z.2 trivial
def solutions (p : Map X Y) (l : PartialMap U X) (r : PartialMap (full K) Y) :
    Sub (functions K X) where
  has q := ∀ {m} (s : K.obj m) (v : Arrow m _),
    (∀ h, q.app (s,v) = l.val s h) ∧ p.app (q.app (s,v)) = r.val s trivial
  stable u _ h := fun s v => h s (v.comp u)
def Acyclic (Z : Simp) : Prop :=
  ∀ {L : Simp} (W : Sub L) (a : PartialMap W Z), ∃ t : Map L Z,
    ∀ {m} (s : L.obj m) h, t.app s = a.val s h
/-- The prescribed partial map stays fixed while the map downstairs varies. -/
def Uniform (p : Map X Y) (l : PartialMap U X) : Prop :=
  ∀ {L : Simp} (W : Sub L) (a : PartialMap (wall W U) X)
    (b : PartialMap (full (times L K)) Y),
    (∀ {m} (t : L.obj m) (s : K.obj m) h, a.val (t,s) (.inr h) = l.val s h) →
    a.post p = b.restr (fun _ _ => trivial) →
    ∃ q : PartialMap (full (times L K)) X, q.restr (fun _ _ => trivial) = a ∧ q.post p = b
variable {p : Map X Y} {l : PartialMap U X}
theorem Uniform.iterate (h : Uniform p l) (a : PartialMap (wall W U) X)
    (v : ∀ {m} (t : L.obj m) (s : K.obj m) r, a.val (t,s) (.inr r) = l.val s r) :
    Uniform p a := by sorry
end Fillers
end Pasting
namespace Theta.Indexed
open Site Ordinary Pasting.Fillers
variable {J : Category.{0,0}} {C : Cat} {a b : J.Obj} {n : Nat}
/-- The diagram index is the opposite of J. -/
structure Source (J : Category.{0,0}) (C : Cat) where
  obj : J.Obj → SetPre C
  res : ∀ {a b}, J.Hom a b → NatMap (obj b) (obj a)
  one : ∀ {a x} (s : (obj a).obj x), (res (J.one a)).app s = s
  mul : ∀ {a b c x} (i : J.Hom a b) (j : J.Hom b c) (s : (obj c).obj x),
    (res i).app ((res j).app s) = (res (J.mul i j)).app s
structure Target (J : Category.{0,0}) (C : Cat) where
  obj : J.Obj → Pre C
  res : ∀ {a b}, J.Hom a b → Transform (obj b) (obj a)
  one : ∀ {a x n} (s : ((obj a).obj x).obj n), ((res (J.one a)).val x).app s = s
  mul : ∀ {a b c x n} (i : J.Hom a b) (j : J.Hom b c) (s : ((obj c).obj x).obj n),
    ((res i).val x).app (((res j).val x).app s) = ((res (J.mul i j)).val x).app s
variable {L M : Source J C} {T : Target J C} {X Y K : Simp} {U : Sub K}
structure SourceMap (L M : Source J C) where
  val : ∀ a, NatMap (L.obj a) (M.obj a)
  natural : ∀ {a b x} (i : J.Hom a b) (s : (L.obj b).obj x),
    (val a).app ((L.res i).app s) = (M.res i).app ((val b).app s)
structure Change (R T : Target J C) where
  val : ∀ a, Transform (R.obj a) (T.obj a)
  natural : ∀ {a b x n} (i : J.Hom a b) (s : ((R.obj b).obj x).obj n),
    ((val a).val x).app (((R.res i).val x).app s) =
      ((T.res i).val x).app (((val b).val x).app s)
def labels (A : SetPre C) (Y : Pre C) : Simp where
  obj n := Site.NatMap A (Y.level n)
  act u f := f.seq (Y.operator u)
  ident _ := Site.NatMap.ext fun _ => (Y.obj _).ident _
  comp u v _ := Site.NatMap.ext fun _ => (Y.obj _).comp u v _
def along {A B : SetPre C} (i : Site.NatMap A B) (Y : Pre C) :
    Map (labels B Y) (labels A Y) :=
  ⟨fun t => i.seq t,fun _ _ => rfl⟩
structure Section (M : Source J C) (T : Target J C) (n : Nat) where
  val : ∀ a, (labels (M.obj a) (T.obj a)).obj n
  natural : ∀ {a b x} (i : J.Hom a b) (s : (M.obj b).obj x),
    (val a).app ((M.res i).app s) = ((T.res i).val x).app ((val b).app s)
theorem Section.ext {d e : Section M T n} (k : ∀ a, d.val a = e.val a) : d = e := by
  cases d
  cases e
  cases funext k
  rfl
def maps (M : Source J C) (T : Target J C) : Simp where
  obj := Section M T
  act u t :=
    ⟨fun a => (labels (M.obj a) (T.obj a)).act u (t.val a),fun i s =>
      (congrArg ((T.obj _).obj _ |>.act u) (t.natural i s)).trans
        (((T.res i).val _).natural u _).symm⟩
  ident t := Section.ext fun a => (labels (M.obj a) (T.obj a)).ident (t.val a)
  comp u v t := Section.ext fun a => (labels (M.obj a) (T.obj a)).comp u v (t.val a)
def project (i : SourceMap L M) (T : Target J C) : Map (maps M T) (maps L T) where
  app t := ⟨fun a => (i.val a).seq (t.val a),fun f s =>
    (congrArg (t.val _).app (i.natural f s)).trans (t.natural f _)⟩
  natural _ _ := rfl
def cross (M : Source J C) (T : Target J C) (j : J.Hom a b) :
    Map (maps M T) (labels (M.obj b) (T.obj a)) where
  app {n} t := (t.val b).seq ((T.res j).level n)
  natural v _ := Site.NatMap.ext fun _ => ((T.res j).val _).natural v _
def Retractable (T : Target J C) : Prop :=
  ∀ {S : Target J C} (i : Change T S),
    (∀ a x n, Function.Injective (@((i.val a).val x).app n)) →
    (∀ a x, HEquiv ((i.val a).val x)) →
    ∃ r : Change S T, ∀ a x n (s : ((T.obj a).obj x).obj n),
      ((r.val a).val x).app (((i.val a).val x).app s) = s
/-- The strict fibre written directly in each simplicial degree. -/
def fibre (p : Map X Y) (l : PartialMap U X) (r : PartialMap (Pasting.full K) Y) : Simp where
  obj n := {z : (Pasting.functions K X).obj n // (solutions p l r).has z}
  act a t := ⟨_,(solutions p l r).stable a t.property⟩
  ident t := Subtype.ext ((Pasting.functions K X).ident t.val)
  comp a b t := Subtype.ext ((Pasting.functions K X).comp a b t.val)
def ArrowTests (i : SourceMap L M) (top : PartialMap U (maps M T))
    (base : PartialMap (Pasting.full K) (maps L T)) : Prop :=
  ∀ {a b} (j : J.Hom a b), Acyclic (fibre (along (i.val b) (T.obj a))
    (top.post (cross M T j)) (base.post (cross L T j)))
/-- Lemma 12.1, the arrowwise-to-natural implication for the fixed square.
No finiteness condition on the diagram or monicity test on i is needed. -/
theorem natural_extension (i : SourceMap L M) (top : PartialMap U (maps M T))
    (base : PartialMap (Pasting.full K) (maps L T)) (h : Retractable T)
    (e : top.post (project i T) = base.restr (inc U)) (g : ArrowTests i top base) :
    (∃ q : PartialMap (Pasting.full K) (maps M T),
      q.restr (inc U) = top ∧ q.post (project i T) = base) ∧
    Extensible (project i T) top base ∧ Acyclic (fibre (project i T) top base) := by sorry
/-- Simultaneous lifting with the same boundary for every simplex of the parameter. -/
theorem natural_uniform (i : SourceMap L M) (top : PartialMap U (maps M T))
    (h : Retractable T) (g : ∀ {a b} (j : J.Hom a b),
      Uniform (along (i.val b) (T.obj a)) (top.post (cross M T j))) :
    Uniform (project i T) top := by sorry
end Theta.Indexed
end WeakUnits
