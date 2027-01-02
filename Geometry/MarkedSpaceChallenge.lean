module
public import Std
@[expose] public section
namespace WeakUnits.Fibres
universe u v
variable {B : Type u} {X : B → Type v} {directions : Nat} {P : Fin directions → B → B → B → Prop}
abbrev Ops (Y : B → Type v) (P : Fin directions → B → B → B → Prop) := ∀ {i a b c}, P i a b c → Y a → Y b → Y c
def Strict {Y : B → Type v} (m : Ops Y P) : Prop := (∀ {i a b c d e f} (ab : P i a b d) (dc : P i d c f)
    (bc : P i b c e) (ae : P i a e f) (x : Y a) (y : Y b) (z : Y c), m dc (m ab x y) z = m ae x (m bc y z)) ∧
  (∀ {i j a b c d e f g h k}, i < j → ∀ (ab : P j a b e) (cd : P j c d f) (ef : P i e f k)
      (ac : P i a c g) (bd : P i b d h) (gh : P j g h k)
      (x : Y a) (y : Y b) (z : Y c) (w : Y d), m ef (m ab x y) (m cd z w) = m gh (m ac x z) (m bd y w))
end WeakUnits.Fibres
namespace WeakUnits.Cells
open WeakUnits.Fibres
universe u
structure Signature (B : Type u) (d : Nat) (directions : Nat := 4) where
  P : Fin directions → B → B → B → Prop
  below : ∀ {i a b c}, P i a b c → i.val < d
  unique : ∀ {i a b c f}, P i a b c → P i a b f → c = f
  triple : ∀ {i a b c e f}, P i a b e → P i b c f → ∃ g, P i e c g ∧ P i a f g
  rect : ∀ {i j a b c d e f g h}, i < j → P j a b e → P j c d f → P i a c g → P i b d h → ∃ k, P i e f k ∧ P j g h k
variable {B C E : Type u} {d directions : Nat} {S : Signature B d directions}
    {T : Signature C d directions} {U : Signature E d directions}
structure Layer (S : Signature B d directions) where
  X : B → Type u
  op : Ops X S.P
  laws : Strict (P := S.P) (Y := X) op
def initial (directions : Nat := 4) : Signature PUnit.{u+1} 0 directions :=
  ⟨fun _ _ _ _ => False, fun h => False.elim h, fun h => False.elim h, fun h => False.elim h, fun _ h => False.elim h⟩
namespace Layer
variable (A : Layer S)
structure Ends where
  wall : B
  src : A.X wall
  tgt : A.X wall
inductive Join : Fin directions → A.Ends → A.Ends → A.Ends → Prop
  | low {i a b c} (p : S.P i a b c) (x x' : A.X a) (y y' : A.X b) :
    Join i ⟨a,x,x'⟩ ⟨b,y,y'⟩ ⟨c,A.op p x y,A.op p x' y'⟩
  | top {i : Fin directions} (hi : i.val = d) {a} (x y z : A.X a) : Join i ⟨a,x,y⟩ ⟨a,y,z⟩ ⟨a,x,z⟩
theorem bound {i a b c} (p : A.Join i a b c) : i.val < d+1 := by
  cases p with
  | low p => exact Nat.lt_succ_of_lt (S.below p)
  | top h => exact Nat.lt_succ_of_le (Nat.le_of_eq h)
theorem unique {i a b c f} (p : A.Join i a b c) (q : A.Join i a b f) : c = f := by
  cases p with
  | low p => cases q with
    | low q => cases S.unique p q; rfl
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
  | top h => cases q with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top => rfl
theorem triple {i a b c e f} (ab : A.Join i a b e) (bc : A.Join i b c f) : ∃ g, A.Join i e c g ∧ A.Join i a f g := by
  cases ab with
  | low p x x' y y' => cases bc with
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
    | low q _ _ z z' =>
      obtain ⟨_,r,s⟩ := S.triple p q
      refine ⟨_, .low r _ _ _ _, ?_⟩
      have h := A.laws.1 p r q s x y z
      have h' := A.laws.1 p r q s x' y' z'
      dsimp only at h h'
      rw [h,h']
      exact .low s _ _ _ _
  | top h => cases bc with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top => exact ⟨_,.top h _ _ _,.top h _ _ _⟩
theorem rect {i j a b c e f g h l} (ij : i < j) (ab : A.Join j a b f)
    (ce : A.Join j c e g) (ac : A.Join i a c h) (be : A.Join i b e l) : ∃ k, A.Join i f g k ∧ A.Join j h l k := by
  have lt : i.val < d := Nat.lt_of_lt_of_le ij (Nat.le_of_lt_succ (A.bound ab))
  cases ab with
  | low p x x' y y' => cases ce with
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
    | low q z z' w w' => cases ac with
      | top h => exact (Nat.ne_of_lt lt h).elim
      | low r => cases be with
        | top h => exact (Nat.ne_of_lt lt h).elim
        | low s =>
          obtain ⟨_,t,u⟩ := S.rect ij p q r s
          refine ⟨_,.low t _ _ _ _,?_⟩
          have l := A.laws.2 ij p q t r s u x y z w
          have l' := A.laws.2 ij p q t r s u x' y' z' w'
          dsimp only at l l'
          rw [l,l']
          exact .low u _ _ _ _
  | top h => cases ce with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top => cases ac with
      | top s => exact (Nat.ne_of_lt lt s).elim
      | low r => cases be with
        | top s => exact (Nat.ne_of_lt lt s).elim
        | low s =>
          cases S.unique r s
          exact ⟨_,.low r _ _ _ _,.top h _ _ _⟩
def next : Signature A.Ends (d+1) directions := ⟨A.Join,A.bound,A.unique,A.triple,A.rect⟩
end Layer
def Preserves (Y Z : Layer S) (f : ∀ a, Y.X a → Z.X a) : Prop := ∀ {i a b c} (p : S.P i a b c) (x : Y.X a) (y : Y.X b),
    f c (Y.op p x y) = Z.op p (f a x) (f b y)
structure FaceMap (S : Signature B d directions) (T : Signature C d directions) where
  map : B → C
  joint : ∀ {i a b c}, S.P i a b c → T.P i (map a) (map b) (map c)
namespace FaceMap
variable (f : FaceMap S T)
def ident (S : Signature B d directions) : FaceMap S S := ⟨id, fun h => h⟩
def pull (Y : Layer T) : Layer S where
  X a := Y.X (f.map a)
  op p := Y.op (f.joint p)
  laws := by
    constructor
    · intro _ _ _ _ _ _ _ p q r s
      exact Y.laws.1 (f.joint p) (f.joint q) (f.joint r) (f.joint s)
    · intro _ _ _ _ _ _ _ _ _ _ _ ij p q r s t u
      exact Y.laws.2 ij (f.joint p) (f.joint q) (f.joint r)
        (f.joint s) (f.joint t) (f.joint u)
end FaceMap
structure Step (f : FaceMap S T) (X : Layer S) (Y : Layer T) where
  val : ∀ a, X.X a → Y.X (f.map a)
  mult : Preserves X (f.pull Y) val
def Step.ident (X : Layer S) : Step (FaceMap.ident S) X X := ⟨fun _ => id,fun _ _ _ => rfl⟩
abbrev Parallel (A : Layer S) := ∀ b, A.X b → A.X b → Prop
variable {X : Layer S} (Y : Layer X.next) (i : Fin directions) (h : i.val = d)
abbrev Hom (Y : Layer X.next) {a} (x y : X.X a) := Y.X ⟨a,x,y⟩
def times {a} {x y z : X.X a} : Hom Y x y → Hom Y y z → Hom Y x z := Y.op (i := i) (Layer.Join.top h x y z)
def Acts (R : Parallel Y) {a} {x : X.X a} (e : Hom Y x x) : Prop := (∀ (y : X.X a) (f : Hom Y x y), R _ (times Y i h e f) f) ∧
  (∀ (y : X.X a) (f : Hom Y y x), R _ (times Y i h f e) f)
def HasUnits (R : Parallel Y) : Prop := ∀ a (x : X.X a), ∃ e : Hom Y x x, Acts Y i h R e
def CompatibleUnits (Y : Layer X.next) (i : Fin directions) (h : i.val = d) (R : Parallel Y) : Prop :=
  ∀ {j a b c} (p : S.P j a b c) (x : X.X a) (y : X.X b)
    (e : Hom Y x x) (f : Hom Y y y), Acts Y i h R e → Acts Y i h R f → Acts Y i h R (x := X.op p x y) (Y.op (.low p x x y y) e f)
end WeakUnits.Cells
namespace WeakUnits.Cells.Native
variable {B C : Type} {d directions : Nat} {S : Signature B d directions}
    {i : Fin directions} {a b c : B} {A : Layer S}
abbrev bd (u v : A.X a) : A.Ends := ⟨a,u,v⟩
abbrev low (p : S.P i a b c) (r s : A.X a) (t u : A.X b) :
    A.next.P i (bd r s) (bd t u) (bd (A.op p r t) (A.op p s u)) := Layer.Join.low p r s t u
abbrev high (h : d < directions) (p q r : A.X a) : A.next.P ⟨d,h⟩ (bd p q) (bd q r) (bd p r) := Layer.Join.top (A := A) (i := ⟨d,h⟩) rfl p q r
end WeakUnits.Cells.Native
/-! ## Simplicial homotopy and the mapping test for weak equivalences -/
namespace WeakUnits.Pasting
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k l : Nat}
def ident (m : Nat) : Arrow m m := ⟨fun i _ => i, fun _ hi => hi, fun _ _ _ _ h => h⟩
def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k := ⟨fun i h => g.atV _ (f.bound i h), fun i h => g.bound _ (f.bound i h),
   fun i j hi hj h => g.mono _ _ _ _ (f.mono i j hi hj h)⟩
def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
end Arrow
structure Simp where
  obj : Nat → Type
  act : ∀ {k m}, Arrow k m → obj m → obj k
  ident : ∀ {m} (x : obj m), act (Arrow.ident m) x = x
  comp : ∀ {k m n} (f : Arrow k m) (g : Arrow m n) (x : obj n), act f (act g x) = act (f.comp g) x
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
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x), val (X.act f x) (A.stable f h) = Z.act f (val x h)
theorem PartialMap.ext {f g : PartialMap A Z}
    (e : ∀ {m} (x : X.obj m) (h : A.has x), f.val x h = g.val x h) : f = g := by
  cases f; cases g; dsimp at e
  cases funext fun m => funext fun x => funext (@e m x)
  rfl
variable {X Y K L P D : Simp} {A B C : Sub X} {U V : Sub Y}
def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L :=
  ⟨fun x h => p.app (f.val x h), fun b x h => by rw [f.natural, p.natural]⟩
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K := ⟨fun x a => f.val x (h x a), fun b x hx => f.natural b x (h x hx)⟩
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K := ⟨fun x => g.app (f.app x), fun b x => by rw [f.natural, g.natural]⟩
def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
def Cylinder.const (i : Fin 2) (n : Nat) : Arrow n 1 := ⟨fun _ _ => i, fun _ _ => Nat.le_of_lt_succ i.isLt, fun _ _ _ _ _ => Nat.le_refl _⟩
open Cylinder (const)
structure Homotopy (a b : Map X Y) where
  run : ∀ {n}, X.obj n → Arrow n 1 → Y.obj n
  natural : ∀ {m n} (u : Arrow m n) (x : X.obj n) t, run (X.act u x) (u.comp t) = Y.act u (run x t)
  start : ∀ {n} (x : X.obj n), run x (const 0 n) = a.app x
  finish : ∀ {n} (x : X.obj n), run x (const 1 n) = b.app x
inductive Homotopic : Map X Y → Map X Y → Prop where
  | step {a b : Map X Y} : Homotopy a b → Homotopic a b
  | symm {a b : Map X Y} : Homotopic a b → Homotopic b a
  | trans {a b c : Map X Y} : Homotopic a b → Homotopic b c → Homotopic a c
def HEquiv (a : Map X Y) := ∃ g : Map Y X, Homotopic (a.thenMap g) (identity X) ∧ Homotopic (g.thenMap a) (identity Y)
theorem Arrow.ext {m n} {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f; cases g; dsimp at e
  cases funext fun i => funext (e i)
  rfl
def Arrow.pick {n} (i : Fin (n+1)) : Arrow 0 n := ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => Nat.le_refl _⟩
def discrete (D : Type) : Simp := ⟨fun _ => D, fun _ => id, fun _ => rfl, fun _ _ _ => rfl⟩
def simplex (n : Nat) : Simp := ⟨fun m => Arrow m n, fun f g => f.comp g, fun _ => rfl, fun _ _ _ => rfl⟩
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
  assoc : ∀ {x y z t} (f : hom x y) (g : hom y z) (h : hom z t), mul (mul f g) h = mul f (mul g h)
  pt : Obj
  last : ∀ x, hom x pt
  unique : ∀ {x} (f : hom x pt), f = last x
structure Pre (C : Cat) where
  obj : C.Obj → Simp
  act : ∀ {x y}, C.hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (t : (obj z).obj n), (act f).app ((act g).app t) = (act (C.mul f g)).app t
variable {C : Cat}
structure Transform (F G : Pre C) where
  val : ∀ x, Map (F.obj x) (G.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (t : (F.obj y).obj n), (val x).app ((F.act f).app t) = (G.act f).app ((val y).app t)
def times (K L : Simp) : Simp := ⟨fun n => K.obj n × L.obj n, fun u t => (K.act u t.1,L.act u t.2),
   fun t => Prod.ext (K.ident t.1) (L.ident t.2), fun u v t => Prod.ext (K.comp u v t.1) (L.comp u v t.2)⟩
def Transform.id (X : Pre C) : Transform X X := ⟨fun x => Pasting.identity (X.obj x),fun _ _ => rfl⟩
def Transform.thenMap {F G K : Pre C} (a : Transform F G) (b : Transform G K) : Transform F K where
  val x := (a.val x).thenMap (b.val x)
  natural := by
    intro x y n f t
    exact (congrArg (fun z => (b.val x).app z) (a.natural f t)).trans (b.natural f _)
def InjectiveFor (P : ∀ {K L : Simp}, Map K L → Prop) (X : Pre C) : Prop := ∀ {F G : Pre C} (a : Transform F G),
    (∀ y n, Function.Injective (@Map.app _ _ (a.val y) n)) → (∀ y, P (a.val y)) → ∀ b : Transform F X, ∃ c : Transform G X, a.thenMap c = b
end WeakUnits.Theta
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z A B : Simp} {U V : Sub K} {n : Nat}
namespace Track
abbrev slab (K : Simp) := times K (simplex 1)
def line (U : Sub K) : Sub (slab K) := ⟨fun t => U.has t.1, fun u _ h => U.stable u h⟩
def along (p : PartialMap (line U) X) (i : Fin 2) : PartialMap U X :=
  ⟨fun x h => p.val (x,const i _) h,fun u x h => p.natural u (x,const i _) h⟩
theorem mono (u : Below U V) : Below (line U) (line V) := fun t h => u t.1 h
end Track
open Track
namespace PathObject
def ExtendAt (X : Simp) (i : Fin 2) (u : Below U V) := ∀ (a : PartialMap (line U) X) (b : PartialMap V X), along a i = b.restr u →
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
      natural := fun u x => (congrArg (fun y => b.app (t.app (y,u.comp x.2))) (a.natural u x.1)).trans
          ((congrArg b.app (t.natural u (a.app x.1,x.2))).trans (b.natural u _)) }
  natural _ _ := rfl
def pre (a : Map X Y) (A) := change a (identity A)
end Functions
def CylinderKan (X : Simp) : Prop := ∀ {K : Simp} {U V : Sub K} (i : Fin 2) (u : Below U V), ExtendAt X i u
def WeakMap (f : Map X Y) : Prop := ∀ {K}, CylinderKan K → HEquiv (Functions.pre f K)
inductive ConnectedBy (X : Simp) : X.obj 0 → X.obj 0 → Prop
  | edge (z : X.obj 1) : ConnectedBy X (X.act (Cylinder.const 0 0) z) (X.act (Cylinder.const 1 0) z)
  | rev {x y} : ConnectedBy X x y → ConnectedBy X y x
  | join {x y z} : ConnectedBy X x y → ConnectedBy X y z → ConnectedBy X x z
def Meets (d : Map X Y) (y : Y.obj 0) : Prop := ∃ x, ConnectedBy Y (d.app x) y
def IdentityFamilies (d : Map X Y) (r : Map Y X) : Prop := ∀ {Z : Simp} (g : Map Z Y), (∀ z : Z.obj 0, Meets d (g.app z)) →
    Homotopic ((g.thenMap r).thenMap d) g
namespace Graph
def collapse (m : Nat) : Arrow m 0 := ⟨fun _ _ => 0, fun _ _ => Nat.le_refl _, fun _ _ _ _ _ => Nat.le_refl _⟩
end Graph
end WeakUnits.Pasting
namespace WeakUnits.Theta
open Pasting
/-! ## The iterated wreath category, with one inner arrow per crossed slot -/
structure Shape (C : Cat) where
  len : Nat
  slot : Fin len → C.Obj
variable {C : Cat} {m n k : Nat}
def Cross (f : Arrow m n) (i : Fin m) (j : Fin n) : Prop := f.atV i.val (Nat.le_of_lt i.isLt) ≤ j.val ∧ j.val < f.atV (i.val + 1) i.isLt
theorem cross_id {i j : Fin m} (h : Cross (Arrow.ident m) i j) : i = j := Fin.ext (Nat.le_antisymm h.1 (Nat.le_of_lt_succ h.2))
theorem self (i : Fin m) : Cross (Arrow.ident m) i i := ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
theorem same_slot {f : Arrow m n} {i i' : Fin m} {j : Fin n}
    (a : Cross f i j) (b : Cross f i' j) : i = i' := by
  have bound {r s} (h : Cross f r j) (k : Cross f s j) : s.val ≤ r.val := by
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.not_lt_of_ge (Nat.le_trans (f.mono _ _ _ _ lt) k.1) h.2
  exact Fin.ext (Nat.le_antisymm (bound b a) (bound a b))
theorem compose_cross {f : Arrow m n} {g : Arrow n k} {i : Fin m} {j : Fin n} {l : Fin k}
    (a : Cross f i j) (b : Cross g j l) : Cross (f.comp g) i l := ⟨Nat.le_trans (g.mono _ _ _ _ a.1) b.1,
    Nat.lt_of_lt_of_le b.2 (g.mono _ _ _ _ a.2)⟩
theorem slot_exists {g : Arrow n k} (l : Fin k) (p q : Nat)
    (hp : p ≤ n) (hq : q ≤ n) (lo : g.atV p hp ≤ l.val) (hi : l.val < g.atV q hq) : ∃ j : Fin n, p ≤ j.val ∧ j.val < q ∧ Cross g j l := by
  induction q with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (g.mono _ _ _ _ (Nat.zero_le _)) lo) hi)
  | succ q ih =>
    have hq' := Nat.le_of_lt (show q < n from hq)
    by_cases last : l.val < g.atV q hq'
    · obtain ⟨j,h,k,b⟩ := ih hq' last
      exact ⟨j,h,Nat.lt_succ_of_lt k,b⟩
    have le : p ≤ q := by
      apply Nat.le_of_not_gt
      intro lt
      exact Nat.not_lt_of_ge (Nat.le_trans (g.mono _ _ _ _ lt) lo) hi
    exact ⟨⟨q,hq⟩,le,Nat.lt_succ_self _,Nat.le_of_not_gt last,hi⟩
theorem split_cross {f : Arrow m n} {g : Arrow n k} {i : Fin m} {l : Fin k}
    (h : Cross (f.comp g) i l) : ∃ j, Cross f i j ∧ Cross g j l := by
  obtain ⟨j,a,b,c⟩ := slot_exists (g := g) l _ _ (f.bound _ (Nat.le_of_lt i.isLt))
    (f.bound _ i.isLt) h.1 h.2
  exact ⟨j,⟨a,b⟩,c⟩
structure Hom (X Y : Shape C) where
  outer : Arrow X.len Y.len
  inner : ∀ i j, Cross outer i j → C.hom (X.slot i) (Y.slot j)
variable {X Y Z T : Shape C}
theorem Hom.ext {f g : Hom X Y} (eq : f.outer = g.outer)
    (h : ∀ i j a b, f.inner i j a = g.inner i j b) : f = g := by
  cases f; cases g; dsimp at eq h
  subst_vars
  cases funext fun i => funext fun j => funext fun e => h i j e e
  rfl
def unit (X : Shape C) : Hom X X := ⟨Arrow.ident _, fun i _ h => (cross_id h) ▸ C.unit (X.slot i)⟩
noncomputable def mul (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  outer := f.outer.comp g.outer
  inner i k h := let j := Classical.choose (split_cross h)
    let pair := Classical.choose_spec (split_cross h)
    C.mul (f.inner i j pair.1) (g.inner j k pair.2)
theorem component (f : Hom X Y) (g : Hom Y Z) (i j k)
    (a : Cross f.outer i j) (b : Cross g.outer j k) (h : Cross (mul f g).outer i k) :
    (mul f g).inner i k h = C.mul (f.inner i j a) (g.inner j k b) := by
  have same (j' : Fin Y.len) (a' : Cross f.outer i j') (b' : Cross g.outer j' k) :
      C.mul (f.inner i j' a') (g.inner j' k b') = C.mul (f.inner i j a) (g.inner j k b) := by
    obtain rfl := same_slot b' b
    rfl
  exact same _ (Classical.choose_spec (split_cross h)).1 (Classical.choose_spec (split_cross h)).2
theorem left (f : Hom X Y) : mul (unit X) f = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact (component _ _ i i j (self i) b a).trans (C.left _)
theorem right (f : Hom X Y) : mul f (unit Y) = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact (component _ _ i j j b (self j) a).trans (C.right _)
theorem assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z T) : mul (mul f g) h = mul f (mul g h) := by
  refine Hom.ext rfl ?_
  intro i l a b
  obtain ⟨k,fgi,hk⟩ := split_cross (f := f.outer.comp g.outer) (g := h.outer) a
  obtain ⟨j,fi,gj⟩ := split_cross fgi
  erw [component _ _ _ _ _ fgi hk, component _ _ _ _ _ fi gj, component f (mul g h) _ _ _ fi (compose_cross gj hk), component g h _ _ _ gj hk]
  exact C.assoc _ _ _
def horizontal (C : Cat) (m : Nat) : Shape C := ⟨m,fun _ => C.pt⟩
def lift (X : Shape C) (f : Arrow X.len m) : Hom X (horizontal C m) := ⟨f,fun i _ _ => C.last (X.slot i)⟩
theorem lift_unique (f : Hom X (horizontal C m)) : f = lift X f.outer := Hom.ext rfl (fun _ _ a _ => C.unique (f.inner _ _ a))
theorem horizontal_ext {f g : Hom X (horizontal C m)} (h : f.outer = g.outer) : f = g :=
  (lift_unique f).trans ((congrArg (lift X) h).trans (lift_unique g).symm)
noncomputable def wreath (C : Cat) : Cat := ⟨Shape C, Hom, unit, mul, left, right, assoc, horizontal C 0,
    fun X => lift X (Graph.collapse _), fun f => horizontal_ext
      (Arrow.ext fun i h => Nat.eq_zero_of_le_zero (f.outer.bound i h))⟩
def base : Cat := ⟨Unit, fun _ _ => Unit, fun _ => (), fun _ _ => (), fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
   (), fun _ => (), fun _ => rfl⟩
noncomputable def theta : Nat → Cat
  | 0 => base
  | n+1 => wreath (theta n)
namespace Collapse.Wreath
def susp (x : C.Obj) : Shape C := ⟨1,fun _ => x⟩
end Collapse.Wreath
namespace Strings
open Collapse.Wreath
variable {x y z : C.Obj}
abbrev pt (C : Cat) := horizontal C 0
def vertex (X : Shape C) (i : Nat) (hi : i ≤ X.len) : Hom (pt C) X :=
  ⟨⟨fun _ _ => i,fun _ _ => hi,fun _ _ _ _ _ => Nat.le_refl _⟩,fun j => Fin.elim0 j⟩
theorem point_one {p q : Hom (pt C) X} (h : p.outer.first = q.outer.first) : p = q := by
  refine Hom.ext (Arrow.ext ?_) (fun i => Fin.elim0 i)
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact h
def source (x : C.Obj) : Hom (pt C) (susp x) := vertex _ 0 (Nat.zero_le _)
def target (x : C.Obj) : Hom (pt C) (susp x) := vertex _ 1 (Nat.le_refl _)
def up (f : C.hom x y) : Hom (susp x) (susp y) := ⟨Arrow.ident 1,fun _ _ _ => f⟩
theorem up_unit (x : C.Obj) : up (C.unit x) = unit (susp x) := by
  refine Hom.ext rfl ?_
  intro i j h _; obtain rfl := cross_id h; rfl
theorem up_mul (f : C.hom x y) (g : C.hom y z) : mul (up f) (up g) = up (C.mul f g) := by
  refine Hom.ext rfl ?_
  intro i j h k; obtain rfl := cross_id k
  exact component (up f) (up g) i i i (self i) (self i) h
end Strings
end WeakUnits.Theta
/-! ## The lifting test for restriction along a union of representables -/
namespace WeakUnits.Theta.Site
structure SetPre (C : Cat) where
  obj : C.Obj → Type
  res : ∀ {x y}, C.hom x y → obj y → obj x
  ident : ∀ {x} (t : obj x), res (C.unit x) t = t
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z) (t : obj z), res f (res g t) = res (C.mul f g) t
variable {C : Cat} {X Y K L : SetPre C}
def yo {C : Cat} (x : C.Obj) : SetPre C := ⟨fun y => C.hom y x, C.mul, C.left, fun f g t => (C.assoc f g t).symm⟩
structure NatMap (X Y : SetPre C) where
  app : ∀ {x}, X.obj x → Y.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y), app (X.res f s) = Y.res f (app s)
structure Part (X : SetPre C) where
  has : ∀ {x}, X.obj x → Prop
  stable : ∀ {x y} (f : C.hom x y) {s : X.obj y}, has s → has (X.res f s)
def full (X : SetPre C) : Part X := ⟨fun _ => True, fun _ _ _ => trivial⟩
def Below (A B : Part X) : Prop := ∀ {x} (s : X.obj x), A.has s → B.has s
variable {A B D : Part X}
structure Label (A : Part X) (K : SetPre C) where
  val : ∀ {x} (s : X.obj x), A.has s → K.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y) (h : A.has s), val (X.res f s) (A.stable f h) = K.res f (val s h)
namespace Label
def post (a : Label A K) (p : NatMap K L) : Label A L := ⟨fun x h => p.app (a.val x h), fun f x h => by rw [a.natural,p.natural]⟩
def restr (b : Label B K) (h : Below A B) : Label A K := ⟨fun x e => b.val x (h x e), fun f x e => b.natural f _ (h x e)⟩
end Label
def Lifts (p : NatMap K L) (h : Below A B) : Prop := ∀ (a : Label A K) (b : Label B L), a.post p = b.restr h →
    ∃ s : Label B K, s.restr h = a ∧ s.post p = b
variable {Y₀ : Pasting.Simp} {U V : Pasting.Sub Y₀}
def power (T : Pre C) (V : Pasting.Sub Y₀) : SetPre C := ⟨fun x => Pasting.PartialMap V (T.obj x), fun f s => s.post (T.act f),
   fun _ => Pasting.PartialMap.ext fun _ _ => T.ident _, fun f g _ => Pasting.PartialMap.ext fun _ _ => T.comp f g _⟩
def test (T : Pre C) (u : Pasting.Below U V) : NatMap (power T V) (power T U) := ⟨fun s => Pasting.PartialMap.restr s u, fun _ _ => rfl⟩
def Exact (T : Pre C) (A B : Part X) : Prop := ∃ h : Below A B, ∀ {Y : Pasting.Simp} {U V : Pasting.Sub Y} (u : Pasting.Below U V),
    Lifts (test T u) h
end WeakUnits.Theta.Site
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
end WeakUnits.Theta
namespace WeakUnits.Theta.Direct
open Site Pasting
noncomputable section
variable {C : Cat} {n : Nat}
/-! ## Inert globes, horizontal completeness on each suspension, and top fibres -/
structure Cells (C : Cat) where
  disk : C.Obj → Prop
  inert : ∀ {x y}, C.hom x y → Prop
def step (s : Cells C) : Cells (wreath C) where
  disk x := x.len ≤ 1 ∧ ∀ i, s.disk (x.slot i)
  inert f := (∀ i h, f.outer.atV i h = f.outer.first + i) ∧ ∀ i j h, s.inert (f.inner i j h)
def cells : (n : Nat) → Cells (theta n) := Nat.rec (motive := fun n => Cells (theta n)) ⟨fun _ => True,fun _ => True⟩
    (fun _ s => step s)
def Core (z : (theta n).Obj) (A : Part (yo z)) : Prop := ∀ {x} (f : (theta n).hom x z), A.has f ↔
    ∃ y, ∃ a : (theta n).hom x y, ∃ b : (theta n).hom y z, (cells n).disk y ∧ (cells n).inert b ∧ (theta n).mul a b = f
def Segal (T : Pre (theta n)) : Prop := InjectiveFor WeakMap T ∧ ∀ z A, Core z A → Exact T A (full _)
open Strings Collapse.Wreath
variable {X : Pre (wreath C)} {m : Nat}
def axisLast (i j : Nat) (h : i ≤ j) : Arrow 1 j := endpoints i j h (Nat.le_refl j)
def face (X : Pre (wreath C)) (f : Arrow m n) : Map (X.obj (horizontal C n)) (X.obj (horizontal C m)) := X.act (lift (horizontal C m) f)
def Axis (X : Pre (wreath C)) : Prop := let d := face X (Graph.collapse 1)
  IdentityFamilies d (face X (Arrow.pick (0 : Fin 2))) ∧ ∀ t : (X.obj (horizontal C 3)).obj 0,
    Meets d ((face X (endpoints 0 2 (Nat.le.step (Nat.le_succ 0)) (Nat.le_succ _))).app t) →
    Meets d ((face X (axisLast 1 3 (Nat.le.step (Nat.le_succ _)))).app t) →
    Meets d ((face X (endpoints 1 2 (Nat.le_succ _) (Nat.le_succ _))).app t)
def inner (X : Pre (wreath C)) : Pre C where
  obj x := X.obj (susp x)
  act f := X.act (up f)
  ident {x _} t := by rw [up_unit]; exact X.ident t
  comp f g t := (X.comp _ _ t).trans (congrArg (fun v => (X.act v).app t) (up_mul f g))
def Axes : (n : Nat) → Pre (theta n) → Prop
  | 0, _ => True
  | n+1, T => Axis (C := theta n) T ∧ Axes n (inner T)
abbrev Objects (X : Pre (wreath C)) := (X.obj (pt C)).obj 0
def fibre (X : Pre (wreath C)) (a b : Objects X) (x : C.Obj) : Simp where
  obj m := {v : (X.obj (susp x)).obj m //
    (X.act (source x)).app v = (X.obj (pt C)).act (Graph.collapse m) a ∧ (X.act (target x)).app v = (X.obj (pt C)).act (Graph.collapse m) b}
  act u v := ⟨(X.obj (susp x)).act u v.val, ((X.act (source x)).natural u v.val).trans
      ((congrArg ((X.obj (pt C)).act u) v.property.1).trans ((X.obj (pt C)).comp u _ a)), ((X.act (target x)).natural u v.val).trans
      ((congrArg ((X.obj (pt C)).act u) v.property.2).trans ((X.obj (pt C)).comp u _ b))⟩
  ident v := Subtype.ext ((X.obj (susp x)).ident v.val)
  comp u w v := Subtype.ext ((X.obj (susp x)).comp u w v.val)
theorem fixed {x y : C.Obj} (X : Pre (wreath C)) (f : C.hom x y) (i : Nat) (h : i ≤ 1)
    (t : (X.obj (susp y)).obj m) : (X.act (vertex (susp x) i h)).app ((X.act (up f)).app t) = (X.act (vertex (susp y) i h)).app t :=
  (X.comp _ _ t).trans (congrArg (fun v => (X.act v).app t) (point_one rfl))
def hom (X : Pre (wreath C)) (a b : Objects X) : Pre C where
  obj := fibre X a b
  act f := {
    app := fun t => ⟨(X.act (up f)).app t.val, (fixed X f 0 (Nat.le_succ _) t.val).trans t.property.1,
      (fixed X f 1 (Nat.le_of_eq rfl) t.val).trans t.property.2⟩
    natural := fun u t => Subtype.ext ((X.act (up f)).natural u t.val) }
  ident t := Subtype.ext ((inner X).ident t.val)
  comp f g t := Subtype.ext ((inner X).comp f g t.val)
def Top : (n : Nat) → Pre (theta n) → Prop := Nat.rec (motive := fun n => Pre (theta n) → Prop)
    (fun T => ∃ (D : Type) (p : Map (T.obj ()) (discrete D)), HEquiv p)
    (fun n recTop T => ∀ a b : Objects (C := theta n) T, recTop (hom T a b))
def Models (T : Pre (theta n)) : Prop := Segal T ∧ Axes n T ∧ Top n T
def Interval {C : Cat} {X Y : Pre C} (p q : Transform X Y) := ∃ H : ∀ x, Pasting.Homotopy (p.val x) (q.val x),
    ∀ {x y m} (f : C.hom x y) (t : (X.obj y).obj m) (u : Pasting.Arrow m 1), (H x).run ((X.act f).app t) u = (Y.act f).app ((H y).run t u)
end
end WeakUnits.Theta.Direct
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}
def Increasing (f : Arrow m n) := ∀ i j hi hj, i < j → f.atV i hi < f.atV j hj
namespace Increasing
theorem ident (m) : Increasing (Arrow.ident m) := fun _ _ _ _ h => h
theorem comp {f : Arrow m n} {g : Arrow n k} (p : Increasing f) (q : Increasing g) :
    Increasing (f.comp g) := fun _ _ _ _ h => q _ _ _ _ (p _ _ _ _ h)
theorem step {f : Arrow m n} (h : Increasing f) (i : Fin m) : f.atV i.val (Nat.le_of_lt i.isLt) < f.atV (i.val+1) i.isLt :=
  h _ _ _ _ (Nat.lt_succ_self _)
end Increasing
structure Wide (C : Cat) where
  has : ∀ {x y}, C.hom x y → Prop
  unit : ∀ x, has (C.unit x)
  comp : ∀ {x y z} {f : C.hom x y} {g : C.hom y z}, has f → has g → has (C.mul f g)
def Wide.all (C : Cat) : Wide C := ⟨fun _ => True,fun _ => trivial,fun _ _ => trivial⟩
def Wide.step (W : Wide C) : Wide (wreath C) where
  has f := Increasing (Hom.outer f) ∧ ∀ i j h, W.has (Hom.inner f i j h)
  unit X := by
    refine ⟨Increasing.ident _,?_⟩
    intro i j h
    obtain rfl := cross_id h
    exact W.unit _
  comp := by
    intro X Y Z f g u v
    refine ⟨u.1.comp v.1,?_⟩
    intro i j h
    obtain ⟨b,s,t⟩ := split_cross (f := Hom.outer f) (g := Hom.outer g) h
    erw [component f g i b j s t h]
    exact W.comp (u.2 _ _ _) (v.2 _ _ _)
noncomputable def site : (n : Nat) → Wide (theta n) := Nat.rec (motive := fun j => Wide (theta j)) (Wide.all _) (fun _ W => W.step)
open Pasting (Simp Map)
variable {W : Wide C} {T : Pre C}
structure Space (W : Wide C) where
  obj : C.Obj → Simp
  act : ∀ {x y} (f : C.hom x y), W.has f → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x) (W.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (u : W.has f) (v : W.has g)
    (t : (obj z).obj n), (act f u).app ((act g v).app t) = (act (C.mul f g) (W.comp u v)).app t
structure Mor (P Q : Space W) where
  val : ∀ x, Map (P.obj x) (Q.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (h : W.has f) (t : (P.obj y).obj n), (val x).app ((P.act f h).app t) = (Q.act f h).app ((val y).app t)
variable {P Q R : Space W}
def Mor.seq (a : Mor P Q) (b : Mor Q R) : Mor P R where
  val x := (a.val x).thenMap (b.val x)
  natural f h t := by simp only [Pasting.Map.thenMap,a.natural,b.natural]
def restrict (W : Wide C) (T : Pre C) : Space W where
  obj := T.obj
  act f _ := T.act f
  ident := T.ident
  comp f g _ _ := T.comp f g
def arrow (W : Wide C) {T' : Pre C} (a : Transform T T') : Mor (restrict W T) (restrict W T') where
  val := a.val
  natural f _ t := a.natural f t
end Positive
end WeakUnits.Theta
namespace WeakUnits.Theta.Site
open Pasting
variable {m n : Nat}
def simplexMap (f : Arrow m n) : Map (simplex m) (simplex n) := ⟨fun g => g.comp f,fun _ _ => rfl⟩
end WeakUnits.Theta.Site
namespace WeakUnits.Theta
open Site
open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}
def Pre.tensor (X : Pre C) (K : Simp) : Pre C where
  obj x := times (X.obj x) K
  act f := ⟨fun t => ((X.act f).app t.1,t.2),fun u t => Prod.ext ((X.act f).natural u t.1) rfl⟩
  ident t := Prod.ext (X.ident t.1) rfl
  comp f g t := Prod.ext (X.comp f g t.1) rfl
def Pre.vary (X : Pre C) (a : Map K L) : Transform (X.tensor K) (X.tensor L) where
  val _ := ⟨fun t => (t.1,a.app t.2),fun u t => Prod.ext rfl (a.natural u t.2)⟩
  natural _ _ := rfl
def Pre.maps (X Y : Pre C) : Simp where
  obj n := Transform (X.tensor (Pasting.simplex n)) Y
  act u t := (X.vary (simplexMap u)).thenMap t
  ident _ := rfl
  comp _ _ _ := rfl
namespace Positive
variable {W : Wide C} {P Q : Space W}
def Space.tensor (P : Space W) (K : Simp) : Space W where
  obj x := times (P.obj x) K
  act f h := ⟨fun t => ((P.act f h).app t.1,t.2), fun u t => Prod.ext ((P.act f h).natural u t.1) rfl⟩
  ident t := Prod.ext (P.ident t.1) rfl
  comp f g h l t := Prod.ext (P.comp f g h l t.1) rfl
def Space.vary (P : Space W) (a : Map K L) : Mor (P.tensor K) (P.tensor L) where
  val _ := ⟨fun t => (t.1,a.app t.2),fun u t => Prod.ext rfl (a.natural u t.2)⟩
  natural _ _ _ := rfl
def Mor.tensor (a : Mor P Q) (K : Simp) : Mor (P.tensor K) (Q.tensor K) where
  val x := ⟨fun t => ((a.val x).app t.1,t.2),fun u t => Prod.ext ((a.val x).natural u t.1) rfl⟩
  natural f h t := Prod.ext (a.natural f h t.1) rfl
def Space.maps (P Q : Space W) : Simp where
  obj n := Mor (P.tensor (Pasting.simplex n)) Q
  act u t := (P.vary (simplexMap u)).seq t
  ident _ := rfl
  comp _ _ _ := rfl
def Mor.into (a : Mor P Q) (R : Space W) : Map (Q.maps R) (P.maps R) := ⟨fun t => (a.tensor _).seq t,fun _ _ => rfl⟩
def restriction (W : Wide C) (X Y : Pre C) : Map (X.maps Y) ((restrict W X).maps (restrict W Y)) := ⟨fun f => arrow W f,fun _ _ => rfl⟩
def Mor.plain (a : Mor P Q) : (P.maps Q).obj 0 where
  val x := ⟨fun t => (a.val x).app t.1,fun u t => (a.val x).natural u t.1⟩
  natural f h t := a.natural f h t.1
namespace Realization
variable {X : Pre (theta n)} {P : Space (site n)} (p : Mor P (restrict (site n) X))
noncomputable def pre (T : Pre (theta n)) := (restriction (site n) X T).thenMap (p.into (restrict (site n) T))
end Realization
end Positive
end WeakUnits.Theta
/-! ## Reading each interval of a column by strict multiplication -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section
open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}
theorem assoc_heq (A : Layer S) {l e g r : B}
    (p : S.P i a b l) (q : S.P i l c e) (u : S.P i b c g) (v : S.P i a g r)
    (x : A.X a) (y : A.X b) (z : A.X c) : HEq (A.op q (A.op p x y) z) (A.op v x (A.op u y z)) := by
  obtain ⟨k,st,ts⟩ := S.triple p u
  cases S.unique st q
  cases S.unique ts v
  exact heq_of_eq (A.laws.1 p q u v x y z)
theorem rect_heq (A : Layer S) {l e g r h m t : B} (ij : i < j)
    (ab : S.P j a b e) (cl : S.P j c l g) (eg : S.P i e g m)
    (ac : S.P i a c r) (bl : S.P i b l h) (rh : S.P j r h t)
    (x : A.X a) (y : A.X b) (z : A.X c) (w : A.X l) : HEq (A.op eg (A.op ab x y) (A.op cl z w)) (A.op rh (A.op ac x z) (A.op bl y w)) := by
  obtain ⟨k,st,ts⟩ := S.rect ij ab cl ac bl
  cases S.unique st eg
  cases S.unique ts rh
  exact heq_of_eq (A.laws.2 ij ab cl eg ac bl rh x y z w)
structure System (S : Signature B d directions) (W : Wide J) where
  atShape : J.Obj → Layer S
  pull : ∀ {x y} (g : J.hom x y), W.has g → Step (FaceMap.ident S) (atShape y) (atShape x)
  unit : ∀ {x a} (v : (atShape x).X a), (pull _ (W.unit x)).val a v = v
  comp : ∀ {x y z a} (g : J.hom x y) (h : J.hom y z) (p : W.has g) (q : W.has h)
    (v : (atShape z).X a), (pull g p).val a ((pull h q).val a v) = (pull (J.mul g h) (W.comp p q)).val a v
def constant (A : Layer S) (W : Wide J) : System S W := ⟨fun _ => A,fun _ _ => Step.ident _,fun _ => rfl,fun _ _ _ _ _ => rfl⟩
variable {N : System S W} {M : System T W}
def System.space (N : System S W) (a : B) : Space W where
  obj x := Pasting.discrete ((N.atShape x).X a)
  act g p := ⟨(N.pull g p).val a,fun _ _ => rfl⟩
  ident t := N.unit t
  comp g h p q t := N.comp g h p q t
variable {N : System A.next W} {M : System A'.next W} {h : d < directions}
/-- Point labels and one diagram in the prescribed hom for each column.
No empty composite is specified. -/
structure String (N : System A.next W) (a : B) (X : Shape J) where
  node : ∀ k, k ≤ X.len → A.X a
  cell : ∀ j : Fin X.len, (N.atShape (X.slot j)).X
    (bd (node j.val (Nat.le_of_lt j.isLt)) (node (j.val+1) j.isLt))
namespace String
theorem ext {r s : String N a X} (p : ∀ k hk, r.node k hk = s.node k hk)
    (q : ∀ j, HEq (r.cell j) (s.cell j)) : r = s := by
  have u := funext fun k => funext (p k)
  cases r; cases s
  dsimp only at u q; cases u
  cases funext fun j => eq_of_heq (q j)
  rfl
def mul (p : S.P i a b c) (r : String N a X) (s : String N b X) : String N c X where
  node k hk := A.op p (r.node k hk) (s.node k hk)
  cell j := (N.atShape _).op (low p _ _ _ _) (r.cell j) (s.cell j)
def layer (N : System A.next W) (X : Shape J) : Layer S where
  X a := String N a X
  op := mul
  laws := by
    constructor
    · intro i a b c l g r p q u v x y z
      apply ext (fun k hk => A.laws.1 p q u v (x.node k hk) (y.node k hk) (z.node k hk))
      exact fun j => assoc_heq (N.atShape (X.slot j)) (low p _ _ _ _) (low q _ _ _ _)
        (low u _ _ _ _) (low v _ _ _ _) (x.cell j) (y.cell j) (z.cell j)
    · intro i j a b c d e f g h k ij ab cd ef ac bd gh x y z w
      apply ext (fun k hk => A.laws.2 ij ab cd ef ac bd gh
        (x.node k hk) (y.node k hk) (z.node k hk) (w.node k hk))
      exact fun v => rect_heq (N.atShape (X.slot v)) ij (low ab _ _ _ _) (low cd _ _ _ _)
        (low ef _ _ _ _) (low ac _ _ _ _) (low bd _ _ _ _) (low gh _ _ _ _)
        (x.cell v) (y.cell v) (z.cell v) (w.cell v)
variable {l m u : Nat}
def Pick (W : Wide J) (X : Shape J) (x : J.Obj) (l u : Nat) := ∀ k : Fin X.len, l ≤ k.val → k.val < u → {p : J.hom x (X.slot k) // W.has p}
def Pick.clip (e : Pick W X x l u) {l' u' : Nat} (p : l ≤ l') (q : u' ≤ u) : Pick W X x l' u' :=
  fun k a b => e k (Nat.le_trans p a) (Nat.lt_of_lt_of_le b q)
variable (r : String N a X) (h : d < directions)
def entry (k : Fin X.len) (f : {p : J.hom x (X.slot k) // W.has p}) := (N.pull f.val f.property).val _ (r.cell k)
def read (l : Nat) : ∀ (u : Nat) (v : l < u) (w : u ≤ X.len), Pick W X x l u →
    (N.atShape x).X (bd (r.node l (Nat.le_trans (Nat.le_of_lt v) w)) (r.node u w))
  | 0,v,_,_ => (Nat.not_lt_zero _ v).elim
  | u+1,v,w,e =>
    if t : l < u then
      (N.atShape x).op (high h _ _ _)
        (read l u t (Nat.le_of_lt w) (e.clip (Nat.le_refl _) (Nat.le_succ _)))
        (r.entry ⟨u,w⟩ (e _ (Nat.le_of_lt t) (Nat.lt_succ_self _)))
    else by
      have z := Nat.le_antisymm (Nat.le_of_lt_succ v) (Nat.le_of_not_gt t)
      subst u
      exact r.entry ⟨l,w⟩ (e _ (Nat.le_refl _) (Nat.lt_succ_self _))
def picked (g : Theta.Hom X Y) (p : W.step.has g) (j : Fin X.len) : Pick W Y (X.slot j) (g.outer.atV j.val (Nat.le_of_lt j.isLt))
      (g.outer.atV (j.val+1) j.isLt) := fun k e u => ⟨g.inner j k ⟨e,u⟩,p.2 _ _ _⟩
variable (h : d < directions)
def along (g : Theta.Hom X Y) (p : W.step.has g) (r : String N a Y) : String N a X where
  node k hk := r.node _ (g.outer.bound k hk)
  cell j := r.read h _ _ (p.1.step j) (g.outer.bound _ j.isLt) (picked g p j)
theorem along_unit (r : String N a X) : r.along h _ (W.step.unit X) = r := by sorry
variable (h : d < directions) (g : Theta.Hom Y Z) (p : W.step.has g) (r : String N a Z)
theorem along_comp (f : Theta.Hom X Y) (q : W.step.has f) :
    (r.along h g p).along h f q = r.along h (Theta.mul f g) (W.step.comp q p) := by sorry
def point (N : System A.next W) (t : A.X a) : String N a (pt J) where
  node _ _ := t
  cell j := Fin.elim0 j
def bead {b : A.Ends} (v : (N.atShape x).X b) : String N b.wall (susp x) where
  node k _ := match k with
    | 0 => b.src
    | _+1 => b.tgt
  cell j := by
    obtain rfl : j = (0 : Fin 1) := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    exact v
variable (h : d < directions) (p : S.P i a b c) (r : String N a X) (s : String N b X)
theorem read_mul (t : l < u) (w : u ≤ X.len) (e : Pick W X x l u) : (mul p r s).read h l u t w e = (N.atShape x).op (low p _ _ _ _)
      (r.read h l u t w e) (s.read h l u t w e) := by sorry
def pull (N : System A.next W) (g : Theta.Hom X Y) (q : W.step.has g) : Step (FaceMap.ident S) (layer N Y) (layer N X) where
  val _ := along h g q
  mult := by
    intro i a b c p r s
    refine ext (fun _ _ => rfl) ?_
    exact fun j => heq_of_eq (read_mul h p r s (q.1.step j) (g.outer.bound _ j.isLt) (picked g q j))
end String
def extend (h : d < directions) (N : System A.next W) : System S W.step where
  atShape := String.layer N
  pull g q := String.pull h N g q
  unit r := String.along_unit h r
  comp f g q p r := String.along_comp h g p r f q
end Native
end
end WeakUnits.Cells
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
namespace Native
variable {B C D : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {A : Layer S} {A' : Layer T} {h : d < w} {f : FaceMap S T}
inductive Tower (w : Nat) : {B : Type} → {d : Nat} → Signature B d w → Nat → Type 1 where
  | last {B : Type} {d : Nat} {S : Signature B d w} (A : Layer S) : Tower w S 0
  | step {B : Type} {d n : Nat} {S : Signature B d w} (h : d < w) (A : Layer S)
      (U : Tower w A.next n) : Tower w S (n+1)
abbrev Globular (n : Nat) := Tower n (initial n) n
namespace Tower
def system : {B : Type} → {d n : Nat} → {S : Signature B d w} → Tower w S n → System S (site n)
  | _,_,_,_,.last A => constant A (site 0)
  | _,_,_,_,.step h _ U => extend h (system U)
def nerve (U : Tower w S n) (a : B) := U.system.space a
end Tower
namespace Recognition
abbrev Family (U : Tower w S n) (Y : B → Pre (theta n)) := ∀ a, Mor (U.nerve a) (restrict (site n) (Y a))
end Recognition
end Native
end
end WeakUnits.Cells
/-! ## Recursive tests and the universal property -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy HEquiv)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {U : Tower w S n} {Y : B → Pre (theta n)}
variable {V : Tower w A.next n} {X : B → Pre (theta (n+1))}
def first (q : Family (.step h A V) X) (a : B) (x : A.X a) := ((q a).val (theta (n+1)).pt).app (m := 0) (String.point V.system x)
def rooms (q : Family (.step h A V) X) (b : A.Ends) := Theta.Direct.hom (C := theta n) (X b.wall) (first q _ b.src) (first q _ b.tgt)
def Inside (q : Family (.step h A V) X) (r : Family V (rooms q)) := ∀ (b : A.Ends) (x : (theta n).Obj) (m : Nat) (t : (V.system.atShape x).X b),
    (((r b).val x).app (m := m) t).val = ((q b.wall).val (susp x)).app (m := m) (String.bead (N := V.system) t)
/-- At positive height test objects and descend into every prescribed hom.
At height zero require bijectivity, including when the original tower is a set. -/
def Tests : {B : Type} → {d n : Nat} → {S : Signature B d w} → (U : Tower w S n) → {Y : B → Pre (theta n)} → Family U Y → Prop
  | _,_,_,_,.last A,Y,q =>
    ∀ a, let l := fun t : A.X a => ((q a).val ()).app (m := 0) t
         (∀ y, ∃ x, ConnectedBy ((Y a).obj ()) (l x) y) ∧ (∀ x y, ConnectedBy ((Y a).obj ()) (l x) (l y) → x = y)
  | _,_,n+1,_,.step _ _ V,Y,q =>
    (∀ a y, ∃ x, ConnectedBy ((Y a).obj (theta (n+1)).pt) (first q a x) y) ∧ ∃ r : Family V (rooms q), Inside q r ∧ Tests V r
def relation (q : Family U Y) : Parallel (U.system.atShape (theta n).pt) := fun a x y => ConnectedBy ((Y a).obj (theta n).pt)
    (((q a).val _).app (m := 0) x) (((q a).val _).app (m := 0) y)
def Identity (q : Family (.step h A V) X) (r : Family V (rooms q))
    {a} (x : A.X a) (v : (V.system.atShape (theta n).pt).X (bd x x)) := ∃ u : ((rooms q (bd x x)).obj (theta n).pt).obj 0,
    u.val = ((X a).act ((theta (n+1)).last (susp (theta n).pt))).app (first q a x) ∧
    ConnectedBy _ (((r (bd x x)).val (theta n).pt).app (m := 0) v) u
def Units : {B : Type} → {d n : Nat} → {S : Signature B d w} → (U : Tower w S n) → {Y : B → Pre (theta n)} → Family U Y → Prop
  | _,_,_,_,.last _,_,_ => True
  | _,d,n+1,_,.step h A V,_,q =>
    ∃ r : Family V (rooms q), Inside q r ∧ Units V r ∧ let L := V.system.atShape (theta n).pt
      HasUnits L ⟨d,h⟩ rfl (relation r) ∧ CompatibleUnits L ⟨d,h⟩ rfl (relation r) ∧
      ∀ a (x : A.X a) (v : L.X (bd x x)), Acts L ⟨d,h⟩ rfl (relation r) v ↔ Identity q r x v
variable {C : Cat} {W : Wide C} {P Q : Space W}
end
end WeakUnits.Cells.Native.Recognition.Visible
namespace WeakUnits.Theta
open Site
open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}
def Transform.tensor (a : Transform X Y) (K : Simp) : Transform (X.tensor K) (Y.tensor K) where
  val x := ⟨fun t => ((a.val x).app t.1,t.2),fun u t => Prod.ext ((a.val x).natural u t.1) rfl⟩
  natural f t := Prod.ext (a.natural f t.1) rfl
def Transform.into (a : Transform X Y) (T : Pre C) : Map (Y.maps T) (X.maps T) :=
  ⟨fun t => (a.tensor _).thenMap t,fun _ _ => rfl⟩
end WeakUnits.Theta
namespace WeakUnits.Theta
structure Fun (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y}, C.hom x y → D.hom (obj x) (obj y)
  ident : ∀ x, map (C.unit x) = D.unit (obj x)
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z), map (C.mul f g) = D.mul (map f) (map g)
namespace Positive
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {m n k : Nat}
section
variable {W : Wide C} {D : Cat} {V : Wide D} {P Q : Space V}
structure Index (W : Wide C) (V : Wide D) extends Fun C D where
  keep : ∀ {x y} {f : C.hom x y}, W.has f → V.has (map f)
def Space.pull (P : Space V) (F : Index W V) : Space W where
  obj x := P.obj (F.obj x)
  act f h := P.act (F.map f) (F.keep h)
  ident := by
    intro x n t
    have e (f : D.hom (F.obj x) (F.obj x)) (a : V.has f) (b : f = D.unit (F.obj x)) : (P.act f a).app t = t := by subst f; exact P.ident _
    exact e _ _ (F.ident _)
  comp := by
    intro x y z n f g h k t
    refine (P.comp _ _ _ _ _).trans ?_
    have e {a b : D.hom (F.obj x) (F.obj z)} (u : V.has a) (v : V.has b) (w : a = b) : (P.act a u).app t = (P.act b v).app t := by cases w; rfl
    exact e _ _ (F.comp f g).symm
def Mor.pull (a : Mor P Q) (F : Index W V) : Mor (P.pull F) (Q.pull F) :=
  ⟨fun x => a.val (F.obj x),fun f h t => a.natural (F.map f) (F.keep h) t⟩
end
namespace Rect
variable {D : Cat} {V : Wide D} {W : Wide C}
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
def inj (W : Wide C) : Wide (delta C) where
  has f := Increasing f.1 ∧ W.has f.2
  unit _ := ⟨Increasing.ident _,W.unit _⟩
  comp u v := ⟨u.1.comp v.1,W.comp u.2 v.2⟩
def product : Nat → Cat := Nat.rec base (fun _ C => delta C)
def block (m : Nat) (x : C.Obj) : Shape C := ⟨m,fun _ => x⟩
def uniform (f : Arrow m n) (a : C.hom x y) : Hom (block m x) (block n y) := ⟨f,fun _ _ _ => a⟩
theorem block_unit (m : Nat) (x : C.Obj) : uniform (Arrow.ident m) (C.unit x) = unit (block m x) := by
  refine Hom.ext rfl ?_
  intro i j h _; obtain rfl := cross_id h; rfl
theorem block_mul (f : Arrow m n) (g : Arrow n k) (a : C.hom x y) (b : C.hom y z) :
    uniform (f.comp g) (C.mul a b) = mul (uniform f a) (uniform g b) := by
  refine Hom.ext rfl ?_
  intro i j _ h; obtain ⟨l,u,v⟩ := split_cross (f := f) (g := g) h
  exact (component (uniform f a) (uniform g b) i l j u v h).symm
noncomputable def next (F : Index V W) : Index (inj V) W.step where
  obj t := block t.1 (F.obj t.2)
  map f := uniform f.1 (F.map f.2)
  ident t := by
    change uniform (Arrow.ident t.1) (F.map (D.unit t.2)) = _
    rw [F.ident]; exact block_unit _ _
  comp f g := by
    change uniform (Arrow.comp f.1 g.1) (F.map (D.mul f.2 g.2)) = _
    rw [F.comp]; exact block_mul _ _ _ _
  keep h := ⟨h.1,fun _ _ _ => F.keep h.2⟩
end Rect
end Positive
end WeakUnits.Theta
namespace WeakUnits.Geometry.MarkedSpaceTest
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Cells Cells.Native Cells.Native.Recognition
open Cells.Native.Recognition.Visible (Tests Units rooms Inside relation)
open Pasting (ConnectedBy HEquiv)
noncomputable section
/-- The product of injective simplex categories and its rectangular functor. -/
def axes : (n : Nat) → Wide (Rect.product n) :=
  Nat.rec (motive := fun n => Wide (Rect.product n)) (Wide.all _) (fun _ W => Rect.inj W)
def rho : (n : Nat) → Index (axes n) (site n) :=
  Nat.rec (motive := fun n => Index (axes n) (site n))
    ⟨⟨fun _ => (),fun _ => (),fun _ => rfl,fun _ _ => rfl⟩,fun _ => trivial⟩ (fun _ F => Rect.next F)
variable {n : Nat} {X : Pre (theta n)} {R : Space (axes n)}
abbrev Rows (X : Pre (theta n)) := (restrict (site n) X).pull (rho n)
abbrev Grid (U : Globular n) := (U.nerve .unit).pull (rho n)
/-- The arrows of the replacement are objectwise homotopy equivalences.
The target has the injective lifting property on all rectangular diagrams. -/
def Resolved (e : Mor (Rows X) R) : Prop :=
  (∀ x, HEquiv (e.val x)) ∧
  ∀ {A B : Space (axes n)} (i : Mor A B), (∀ x m, Function.Injective (@(i.val x).app m)) →
    (∀ x, Pasting.WeakMap (i.val x)) → ∀ p : Mor A R, ∃ q : Mor B R, i.seq q = p
/-- Restrict a whole simplicial family to rectangles and apply the replacement. -/
def projection (U : Globular n) (e : Mor (Rows X) R) :
    Pasting.Map ((U.nerve .unit).maps (restrict (site n) X)) ((Grid U).maps R) :=
  ⟨fun f => (f.pull (rho n)).seq e,fun _ _ => rfl⟩
def Comparison {L X Y : Pasting.Simp} (i : Pasting.Map L X) (f : Pasting.Map X Y) :=
  ∃ (K : Pasting.Simp) (j : Pasting.Map K Y) (u : Pasting.Map L K),
    (∀ m, Function.Injective (@j.app m)) ∧ HEquiv u ∧ i.thenMap f = u.thenMap j ∧
    ∀ {m} (r : Y.obj m), (∃ b, j.app b = r) ↔ ∀ a : Fin (m+1), ∃ v : L.obj 0,
      ConnectedBy Y (f.app (i.app v)) (Y.act (Pasting.Arrow.pick a) r)
structure Disks where
  high : ∀ n : Nat, Fin n → (theta n).Obj
  low : ∀ n : Nat, Fin n → (theta n).Obj
  drop : ∀ n : Nat, ∀ i : Fin n, (theta n).hom (high n i) (low n i)
  first : ∀ n, high (n+1) 0 = susp (theta n).pt
  next : ∀ n (i : Fin n), high (n+1) i.succ = susp (high n i)
  base : ∀ n, low (n+1) 0 = (theta (n+1)).pt
  lower : ∀ n (i : Fin n), low (n+1) i.succ = susp (low n i)
  start : ∀ n, HEq (drop (n+1) 0) ((theta (n+1)).last (susp (theta n).pt))
  lift : ∀ n (i : Fin n), HEq (drop (n+1) i.succ) (up (drop n i))
variable {B : Type} {d w : Nat} {S : Signature B d w}
abbrev Marks (D : Disks) (U : Tower w S n) :=
  ∀ a : B, ∀ i : Fin n, (U.system.atShape (D.high n i)).X a → Prop
def changeShape (U : Tower w S n) {x y : (theta n).Obj} {a : B} (e : x = y)
    (v : (U.system.atShape y).X a) : (U.system.atShape x).X a :=
  cast (congrArg (fun t => (U.system.atShape t).X a) e.symm) v
/-- The marked 1-cells are exactly loops acting by identity on both sides.
The successor marks are determined by the same test within each hom. -/
def Records (D : Disks) : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    (U : Tower w S n) → {Y : B → Pre (theta n)} → Family U Y → Marks D U → Prop
  | _,_,_,_,.last _,_,_,_ => True
  | _,d,n+1,_,.step h A V,_,q,M =>
    ∃ r : Family V (rooms q), Inside q r ∧
      (∀ a (t : Cells.Native.String V.system a (susp (theta n).pt)),
       M a 0 (changeShape (.step h A V) (D.first n) t) ↔
       ∃ x : A.X a, ∃ v : Cells.Hom (V.system.atShape (theta n).pt) x x,
         Acts _ ⟨d,h⟩ rfl (relation r) v ∧ Cells.Native.String.bead (N := V.system) v = t) ∧
      Records D V r (fun b i t => M b.wall i.succ (changeShape (.step h A V)
        (D.next n i) (Cells.Native.String.bead (N := V.system) t)))
/-- A source has the recursive coverage tests including the top bijection.
No extension or marked universal property is assumed. -/
abbrev Source (n : Nat) := {U : Globular n // ∃ Y : PUnit → Pre (theta n),
  (∀ a, Theta.Direct.Models (Y a)) ∧ ∃ q : Family U Y, Tests U q}
abbrev N (A : Source n) := A.val.nerve .unit
variable {D : Disks} {A B' C : Source n}
def Keep (M : ∀ U : Source n, Marks D U.val) (f : Mor (N A) (N B')) :=
  ∀ i v, M A .unit i v → M B' .unit i ((f.val _).app (m := 0) v)
def identity (A : Source n) : Mor (N A) (N A) :=
  ⟨fun _ => Pasting.identity _,fun _ _ _ => rfl⟩
def via (f : Mor (N A) (N B')) {Y : PUnit → Pre (theta n)}
    (p : Family B'.val Y) : Family A.val Y := fun a => by cases a; exact f.seq (p .unit)
def Valid (M : Marks D A.val) (T : Pre (theta n))
    (r : ((N A).maps (restrict (site n) T)).obj 0) : Prop :=
  ∀ i v, M .unit i v → ∃ z, ConnectedBy (T.obj (D.high n i)) ((T.act (D.drop n i)).app z)
    ((r.val _).app (v,Pasting.Arrow.ident 0))
/-- The comparison is precomposition with the label and has image precisely
the full subspace of maps sending marked cells to components of degeneracies. -/
def Presents (M : Marks D A.val) {X : Pre (theta n)} (p : Mor (N A) (restrict (site n) X)) :=
  ∀ T : Pre (theta n), Theta.Direct.Segal T → Theta.Direct.Axes n T →
    ∃ (L : Pasting.Simp) (i : Pasting.Map L ((N A).maps (restrict (site n) T))),
      (∀ m, Function.Injective (@i.app m)) ∧
      (∀ {m} (r : ((N A).maps (restrict (site n) T)).obj m),
        (∃ b, i.app b = r) ↔ ∀ j : Fin (m+1),
          Valid M T (((N A).maps (restrict (site n) T)).act (Pasting.Arrow.pick j) r)) ∧
      ∃ f : Pasting.Map (X.maps T) L, HEquiv f ∧ f.thenMap i = Realization.pre p T ∧
        (∃ (R : Space (axes n)) (e : Mor (Rows T) R), Resolved e) ∧
        ∀ (R : Space (axes n)) (e : Mor (Rows T) R), Resolved e →
          HEquiv (projection A.val e) ∧ Comparison i (projection A.val e)
def Natural {X Y : Pre (theta n)} (p : Mor (N A) (restrict (site n) X))
    (q : Mor (N B') (restrict (site n) Y)) (f : Mor (N A) (N B')) (g : Transform X Y) :=
  ∀ T Z : Pre (theta n), ∀ k : Transform T Z, ∀ m (s : (Y.maps T).obj m),
    (Realization.pre p Z).app (((g.into T).app s).thenMap k) =
      (f.tensor _).seq (((Realization.pre q T).app s).seq (arrow (site n) k))
/-- Proposition 7.4. A single functorial choice of complete truncated
realizations satisfies the marked mapping comparison for every complete
target. The DK test asks for essential surjectivity on objects and each
successive hom, and bijectivity on the top fibres. -/
theorem proposition_7_4 (n : Nat) :
  ∃ (D : Disks) (M : ∀ A : Source n, Marks D A.val)
    (R : Source n → PUnit → Pre (theta n)) (p : ∀ A, Family A.val (R A))
    (send : ∀ {A B : Source n} (f : Mor (N A) (N B)), Keep M f →
      Transform (R A .unit) (R B .unit)),
    (∀ A : Source n, (∀ a, Theta.Direct.Models (R A a)) ∧ Tests A.val (p A) ∧
      Units A.val (p A) ∧ Records D A.val (p A) (M A) ∧ Presents (M A) (p A .unit)) ∧
    (∀ A, send (identity A) (fun _ _ h => h) = Transform.id _) ∧
    (∀ {A B C : Source n} (f : Mor (N A) (N B)) (g : Mor (N B) (N C))
      (a : Keep M f) (b : Keep M g), send (f.seq g) (fun i v h => b i _ (a i v h)) =
        (send f a).thenMap (send g b)) ∧
    ∀ {A B : Source n} (f : Mor (N A) (N B)) (a : Keep M f),
      (p A .unit).seq (arrow (site n) (send f a)) = f.seq (p B .unit) ∧
      Natural (p A .unit) (p B .unit) f (send f a) ∧
      ((∀ x, HEquiv ((send f a).val x)) ↔ Tests A.val (via f (p B))) := by
  sorry
end
end WeakUnits.Geometry.MarkedSpaceTest
