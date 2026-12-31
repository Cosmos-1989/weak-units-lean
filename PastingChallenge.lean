module
public import Std

@[expose] public section

/-!
# One-dimensional pasting on the simplex category
An m-simplex is a walk split into m consecutive paths by weakly increasing cuts.
Repeated positions encode identities. The generator inclusion into the nerve
of the free category is tested by maps into simplicial spaces, with a relative
extension problem for every inclusion of vertical simplicial sets.
-/
namespace WeakUnits.Pasting
/-- A map [m] → [n]. Repetition, skipped vertices and constant maps are allowed. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k l : Nat}
/-- Equality of ordinal maps follows from equality of all vertex values. -/
theorem ext {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f; cases g; dsimp at e
  cases funext fun i => funext (e i)
  rfl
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
/-- Image of the first vertex. -/
def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
/-- Image of the last vertex. -/
def last (f : Arrow m n) := f.atV m (Nat.le_refl _)
/-- Length of the smallest consecutive interval containing the image. -/
def span (f : Arrow m n) := f.last - f.first
/-- The first value is a lower bound for the entire image. -/
theorem low (f : Arrow m n) (i) (h : i ≤ m) : f.first ≤ f.atV i h :=
  f.mono _ _ _ _ (Nat.zero_le _)
/-- The final value is an upper bound for the entire image. -/
theorem high (f : Arrow m n) (i) (h : i ≤ m) : f.atV i h ≤ f.last :=
  f.mono _ _ _ _ h
/-- Monotonicity orders the two endpoint values. -/ theorem first_le (f : Arrow m n) : f.first ≤ f.last := f.low _ _
/-- The final value lies in the target ordinal. -/ theorem last_le (f : Arrow m n) : f.last ≤ n := f.bound _ _
/-- Adding the span to the first value gives the last. -/
theorem endpoint (f : Arrow m n) : f.first + f.span = f.last :=
  Nat.add_sub_of_le f.first_le
/-- The span is bounded by the target length. -/ theorem span_le (f : Arrow m n) : f.span ≤ n :=
  Nat.le_trans (Nat.sub_le _ _) f.last_le
/-- Precomposing cannot enlarge the span. -/
theorem span_comp (f : Arrow m n) (g : Arrow n k) : (f.comp g).span ≤ g.span :=
  Nat.le_trans (Nat.sub_le_sub_right (g.high _ f.last_le) _)
    (Nat.sub_le_sub_left (g.low _ (f.bound _ (Nat.zero_le _))) _)
/-- The image spans the full target interval exactly when both endpoints are preserved. -/
theorem covers (f : Arrow m n) : f.span = n ↔ f.first = 0 ∧ f.last = n := by
  constructor
  · intro h
    have top : f.last = n := Nat.le_antisymm f.last_le
      (Nat.le_trans (Nat.le_of_eq h.symm) (Nat.sub_le f.last f.first))
    have e := f.endpoint.trans (top.trans h.symm)
    exact ⟨Nat.add_right_cancel (e.trans (Nat.zero_add f.span).symm),top⟩
  · rintro ⟨a,b⟩
    exact (congrArg (Nat.sub f.last) a).trans ((Nat.sub_zero _).trans b)
/-- The active factor. -/
def norm (f : Arrow m n) : Arrow m f.span where
  atV i h := f.atV i h - f.first
  bound i h := Nat.sub_le_sub_right (f.high i h) _
  mono i j hi hj h := Nat.sub_le_sub_right (f.mono i j hi hj h) _
/-- The normalized map starts at zero. -/ theorem norm_first (f : Arrow m n) : f.norm.first = 0 := Nat.sub_self _
/-- The normalized map ends at the span. -/ theorem norm_last (f : Arrow m n) : f.norm.last = f.span := rfl
end Arrow
/-- A simplicial set with all its operators. -/
structure Simp where
  obj : Nat → Type
  act : ∀ {k m}, Arrow k m → obj m → obj k
  ident : ∀ {m} (x : obj m), act (Arrow.ident m) x = x
  comp : ∀ {k m n} (f : Arrow k m) (g : Arrow m n) (x : obj n),
    act f (act g x) = act (f.comp g) x
/-- The representable simplicial set at [n]. -/
def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
/-- A map of simplicial sets. -/
structure Map (X Y : Simp) where
  app : ∀ {m}, X.obj m → Y.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m), app (X.act f x) = Y.act f (app x)
/-- A simplicial subset. -/
structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y : Simp} {A B C : Sub X}
/-- The entire ambient simplicial set. -/
def full (X : Simp) : Sub X where
  has _ := True
  stable _ _ _ := trivial
/-- Inclusion of simplicial subsets. -/
def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
/-- All simplices of the spine. The image lies at a single vertex or in
one generating edge. -/
def spine (n : Nat) : Sub (simplex n) where
  has f := Arrow.span f ≤ 1
  stable f _ h := Nat.le_trans (Arrow.span_comp f _) h

/-- Maps defined on a subobject, written in ambient coordinates. -/
structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x),
    val (X.act f x) (A.stable f h) = Z.act f (val x h)
/-- Partial maps agree if they agree simplex by simplex. -/ theorem PartialMap.ext {f g : PartialMap A Z}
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
/-- Right lifting property of p against the inclusion h. -/
def Lifts (p : Map K L) (h : Below A B) : Prop :=
  ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b

/-- A simplicial object in simplicial sets. -/
structure Diagram where
  obj : Nat → Simp
  act : ∀ {k m}, Arrow k m → Map (obj m) (obj k)
  ident : ∀ {m n} (x : (obj m).obj n), (act (Arrow.ident m)).app x = x
  comp : ∀ {k m n l} (f : Arrow k m) (g : Arrow m n) (x : (obj n).obj l),
    (act f).app ((act g).app x) = (act (f.comp g)).app x
/-- At each horizontal level, take the simplicial maps of V into that
vertical simplicial set. -/
def Diagram.power (T : Diagram) (V : Sub Y) : Simp where
  obj m := PartialMap V (T.obj m)
  act f x := x.post (T.act f)
  ident _ := PartialMap.ext fun _ _ => T.ident _
  comp f g _ := PartialMap.ext fun _ _ => T.comp f g _
/-- Restriction from V to U in the vertical variable. -/
def Diagram.test (T : Diagram) (u : Below U V) : Map (T.power V) (T.power U) where
  app x := PartialMap.restr x u
  natural _ _ := rfl
namespace Cylinder
/-- The constant simplex at endpoint i of the unit interval. -/
def const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
end Cylinder
/-- The spine maps into T lift against all vertical subobject inclusions. -/
def Local (T : Diagram) : Prop :=
  ∀ {Y : Simp} {U V : Sub Y} (u : Below U V) (n : Nat),
    Lifts (A := spine n) (B := full (simplex n)) (T.test u) (fun _ _ => trivial)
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
/-- Restriction along the retract inclusion. -/
def Diagram.along (T : Diagram) {W : Simp} {B : Sub W} {i : Map Y W} (R : Retract V B i) :
    Map (T.power B) (T.power V) where
  app z := PartialMap.pull z i R.into
  natural _ _ := rfl
/-- The lifting property of an injectively fibrant diagram used in
dimension one. A horizontal mono and a vertical strong deformation
retract specify the two factors of the lifting problem. -/
def LiftsRetracts (T : Diagram) : Prop :=
  ∀ {Y W : Simp} {V : Sub Y} {B : Sub W} {i : Map Y W} (R : Retract V B i),
    ∀ {X : Simp} {A C : Sub X} (h : Below A C), Lifts (T.along R) h

/-- An arbitrary directed multigraph. -/
structure Graph where
  V : Type
  E : Type
  src : E → V
  tgt : E → V
namespace Graph
/-- An edge-labelled walk of k steps, including both endpoints. -/
structure Walk (G : Graph) (k : Nat) where
  vertex : ∀ i : Nat, i ≤ k → G.V
  edge : ∀ i : Nat, i < k → G.E
  source : ∀ i h, G.src (edge i h) = vertex i (Nat.le_of_lt h)
  target : ∀ i h, G.tgt (edge i h) = vertex (i+1) h
variable {G : Graph} {m n k l : Nat}
/-- A walk is determined by its vertices and edges. -/ theorem Walk.ext {p q : Walk G k}
    (v : ∀ i h, p.vertex i h = q.vertex i h)
    (e : ∀ i h, p.edge i h = q.edge i h) : p = q := by
  cases p; cases q; dsimp at v e
  cases funext fun i => funext (v i)
  cases funext fun i => funext (e i)
  rfl
/-- Restriction to a consecutive interval of edges. -/
def Walk.segment (p : Walk G k) (a : Nat) (h : a + n ≤ k) : Walk G n where
  vertex i hi := p.vertex (a+i) (Nat.le_trans (Nat.add_le_add_left hi a) h)
  edge i hi := p.edge (a+i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi a) h)
  source _ _ := p.source _ _
  target _ _ := p.target _ _
/-- A decomposition into m successive paths. The sequence of cuts is
allowed to repeat, including at the two end vertices. -/
structure Chain (G : Graph) (m : Nat) where
  len : Nat
  walk : Walk G len
  cuts : Arrow m len
  start : cuts.first = 0
  finish : cuts.last = len
/-- A chain is determined by its length, underlying walk and cuts. -/
theorem Chain.ext {x y : Chain G m} (size : x.len = y.len)
    (v : ∀ i h h', x.walk.vertex i h = y.walk.vertex i h')
    (e : ∀ i h h', x.walk.edge i h = y.walk.edge i h')
    (c : ∀ i h, x.cuts.atV i h = y.cuts.atV i h) : x = y := by
  cases x; cases y; dsimp at *; subst_vars
  cases Walk.ext (fun i h => v i h h) (fun i h => e i h h)
  cases Arrow.ext c
  rfl
/-- Traverse a walk between selected positions and renumber the cuts from zero. -/
def sectionOf (p : Walk G k) (f : Arrow m k) : Chain G m where
  len := f.span
  walk := p.segment f.first (Nat.le_trans (Nat.le_of_eq f.endpoint) f.last_le)
  cuts := f.norm
  start := f.norm_first
  finish := f.norm_last
/-- The vertex depends only on its position. -/ theorem Walk.vertex_congr (p : Walk G k) {i j hi hj} (h : i = j) :
    p.vertex i hi = p.vertex j hj := by subst j; rfl
/-- The edge depends only on its position. -/ theorem Walk.edge_congr (p : Walk G k) {i j hi hj} (h : i = j) :
    p.edge i hi = p.edge j hj := by subst j; rfl
/-- An active cut map retains the whole underlying walk. -/
theorem section_active (p : Walk G k) (f : Arrow m k) (h : f.span = k) :
    sectionOf p f = (⟨k,p,f,(f.covers.mp h).1,(f.covers.mp h).2⟩ : Chain G m) := by
  obtain ⟨e,_⟩ := f.covers.mp h
  apply Chain.ext h
  · intro i hi hj; exact p.vertex_congr ((congrArg (· + i) e).trans (Nat.zero_add i))
  · intro i hi hj; exact p.edge_congr ((congrArg (· + i) e).trans (Nat.zero_add i))
  · intro i hi
    exact (congrArg (Nat.sub (f.atV i hi)) e).trans (Nat.sub_zero _)
/-- Reading the walk with its own cuts recovers the original chain. -/
theorem recover (x : Chain G m) : sectionOf x.walk x.cuts = x :=
  section_active _ _ (x.cuts.covers.mpr ⟨x.start,x.finish⟩)
/-- Pull back along a simplicial operator, retaining exactly the part
traversed by the operator. -/
def restrict (f : Arrow m n) (x : Chain G n) : Chain G m :=
  sectionOf x.walk (f.comp x.cuts)
/-- Restricting a section is the same as taking a section with the composite cut map. -/
theorem restrict_section (p : Walk G k) (g : Arrow n k) (f : Arrow m n) :
    restrict f (sectionOf p g) = sectionOf p (f.comp g) := by
  have h : g.first ≤ (f.comp g).first := g.low _ (f.bound _ (Nat.zero_le _))
  have eq (i : Nat) : g.first + ((f.comp g.norm).first + i) = (f.comp g).first + i :=
    (Nat.add_assoc _ _ _).symm.trans (congrArg (· + i) (Nat.add_sub_of_le h))
  apply Chain.ext
  · exact Nat.sub_sub_sub_cancel_right h
  · intro i _ _; exact p.vertex_congr (eq i)
  · intro i _ _; exact p.edge_congr (eq i)
  · intro i hi; exact Nat.sub_sub_sub_cancel_right h
/-- Path-category nerve with arbitrary regroupings and outer truncations. -/
def nerve (G : Graph) : Simp where
  obj m := Chain G m
  act := restrict
  ident x := recover x
  comp f g x := restrict_section x.walk (g.comp x.cuts) f
/-- The subobject of walks using at most one edge. -/
def generators (G : Graph) : Sub G.nerve where
  has x := Chain.len x ≤ 1
  stable f x h := Nat.le_trans (Arrow.span_le (f.comp (Chain.cuts x))) h
end Graph
/-- One-dimensional pasting tested against every simplicial space
lifting against vertical deformation retracts and the Segal spines. -/
theorem Graph.pasting_mapping (G : Graph) (T : Diagram) (fib : LiftsRetracts T)
    (loc : Local T) (u : Below U V) :
    Lifts (A := G.generators) (B := full G.nerve) (T.test u) (fun _ _ => trivial) :=
  by sorry
end WeakUnits.Pasting
