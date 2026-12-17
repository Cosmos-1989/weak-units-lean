module
public import WeakUnits.Pasting

@[expose] public section

/-!
# Theorem 1.3 in dimension one on the simplex category

An m-simplex of the path-category nerve is written as the concatenated
walk with m+1 weakly increasing positions, including the endpoints. Its
successive intervals are precisely the m composable paths. A zero length
interval is an identity. Precomposing with any ordinal map regroups those
intervals and discards the outer pieces.

Every walk supplies a characteristic simplex. Its active pullbacks are
unique by the cut positions, even for loops and repeated edge labels.
The length-one stage is the pushout attaching the generating intervals
to the discrete object set. The remaining stages have a Segal certificate
as defined in WeakUnits.Pasting. This does not treat the higher globes.
-/

namespace WeakUnits.Pasting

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

theorem Walk.ext {p q : Walk G k}
    (v : ∀ i h, p.vertex i h = q.vertex i h)
    (e : ∀ i h, p.edge i h = q.edge i h) : p = q := by
  cases p
  cases q
  dsimp at v e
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

theorem Chain.ext {x y : Chain G m} (size : x.len = y.len)
    (v : ∀ i h h', x.walk.vertex i h = y.walk.vertex i h')
    (e : ∀ i h h', x.walk.edge i h = y.walk.edge i h')
    (c : ∀ i h, x.cuts.atV i h = y.cuts.atV i h) : x = y := by
  cases x
  cases y
  dsimp at *
  subst_vars
  cases Walk.ext (fun i h => v i h h) (fun i h => e i h h)
  cases Arrow.ext c
  rfl

def sectionOf (p : Walk G k) (f : Arrow m k) : Chain G m where
  len := f.span
  walk := p.segment f.first (Nat.le_trans (Nat.le_of_eq f.endpoint) f.last_le)
  cuts := f.norm
  start := f.norm_first
  finish := f.norm_last

theorem Walk.vertex_congr (p : Walk G k) {i j hi hj} (h : i = j) :
    p.vertex i hi = p.vertex j hj := by subst j; rfl

theorem Walk.edge_congr (p : Walk G k) {i j hi hj} (h : i = j) :
    p.edge i hi = p.edge j hj := by subst j; rfl

theorem section_active (p : Walk G k) (f : Arrow m k) (h : f.span = k) :
    sectionOf p f = (⟨k,p,f,(f.covers.mp h).1,(f.covers.mp h).2⟩ : Chain G m) := by
  obtain ⟨e,_⟩ := f.covers.mp h
  apply Chain.ext h
  · intro i hi hj
    exact p.vertex_congr ((congrArg (· + i) e).trans (Nat.zero_add i))
  · intro i hi hj
    exact p.edge_congr ((congrArg (· + i) e).trans (Nat.zero_add i))
  · intro i hi
    exact (congrArg (Nat.sub (f.atV i hi)) e).trans (Nat.sub_zero _)

theorem recover (x : Chain G m) : sectionOf x.walk x.cuts = x :=
  section_active _ _ (x.cuts.covers.mpr ⟨x.start,x.finish⟩)

/-- Pull back along a simplicial operator, retaining exactly the part
traversed by the operator. -/
def restrict (f : Arrow m n) (x : Chain G n) : Chain G m :=
  sectionOf x.walk (f.comp x.cuts)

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

def nerve (G : Graph) : Simp where
  obj m := Chain G m
  act := restrict
  ident x := recover x
  comp f g x := restrict_section x.walk (g.comp x.cuts) f

def chart (p : Walk G n) : Map (simplex n) G.nerve where
  app f := sectionOf p f
  natural f g := (restrict_section p g f).symm

theorem unique {p q : Walk G k} {f g : Arrow m k}
    (hf : f.span = k) (hg : g.span = k) (e : sectionOf p f = sectionOf q g) :
    p = q ∧ f = g := by
  rw [section_active _ _ hf, section_active _ _ hg] at e
  cases e
  exact ⟨rfl,rfl⟩

def cells (G : Graph) : Cells G.nerve where
  size x := Chain.len x
  shorter f x := Arrow.span_le (f.comp (Chain.cuts x))
  label := G.Walk
  chart := chart
  span _ _ := rfl
  active x := ⟨Chain.walk x, Chain.cuts x, recover x⟩
  unique _ _ _ _ hf hg h := unique hf hg h

/-- The discrete object set, and the stage in which just the
generating intervals have been attached. -/
def objects (G : Graph) := G.cells.stage 0
/-- The subobject of walks using at most one edge. -/
def generators (G : Graph) : Sub G.nerve where
  has x := Chain.len x ≤ 1
  stable f x h := Nat.le_trans (Arrow.span_le (f.comp (Chain.cuts x))) h

def point (v : G.V) : G.Walk 0 where
  vertex _ _ := v
  edge _ h := False.elim (Nat.not_lt_zero _ h)
  source _ h := False.elim (Nat.not_lt_zero _ h)
  target _ h := False.elim (Nat.not_lt_zero _ h)

def collapse (m : Nat) : Arrow m 0 where
  atV _ _ := 0
  bound _ _ := Nat.le_refl _
  mono _ _ _ _ _ := Nat.le_refl _

def constant (v : G.V) (m : Nat) : Chain G m :=
  sectionOf (point (G := G) v) (collapse m)

theorem constant_injective (m : Nat) : Function.Injective (fun v : G.V => constant (G := G) v m) :=
  fun _ _ e => congrArg (fun x : Chain G m => x.walk.vertex 0 (Nat.zero_le _)) e

theorem constant_natural (v : G.V) (f : Arrow m n) :
    restrict f (constant (G := G) v n) = constant (G := G) v m :=
  restrict_section _ _ _

theorem constant_iff (x : Chain G m) :
    G.objects.has x ↔ ∃ v : G.V, constant (G := G) v m = x := by
  constructor
  · intro h
    change x.len ≤ 0 at h
    refine ⟨x.walk.vertex 0 (Nat.zero_le _), Chain.ext (show 0 = x.len by omega) ?_ ?_ ?_⟩
    · intro i hi hj
      exact x.walk.vertex_congr (show 0 = i by omega)
    · intro i hi hj
      omega
    · intro i hi
      have := x.cuts.bound i hi
      change 0 = x.cuts.atV i hi
      omega
  · rintro ⟨v,rfl⟩
    exact Nat.le_refl 0

/-- The graph edge as a walk of exactly one step. -/
def single (e : G.E) : G.Walk 1 where
  vertex i _ := if i = 0 then G.src e else G.tgt e
  edge _ _ := e
  source i hi := (ite_eq_left (show i = 0 by omega)).symm
  target i _ := (ite_eq_right (Nat.succ_ne_zero i)).symm

theorem single_unique (p : G.Walk 1) : single (G := G) (p.edge 0 (by decide)) = p := by
  apply Walk.ext
  · intro i h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact p.source 0 (by decide)
    · exact p.target 0 (by decide)
  · intro i h
    exact p.edge_congr (show 0 = i by omega)

def boundary := (length 1).stage 0

theorem boundary_iff (f : Arrow m 1) :
    boundary.has f ↔ (∀ i h, f.atV i h = 0) ∨ (∀ i h, f.atV i h = 1) := by
  change f.last - f.first ≤ 0 ↔ _
  constructor
  · intro h
    have := f.last_le
    have := f.first_le
    by_cases a : f.first = 0
    · left
      intro i hi
      have := f.high i hi
      omega
    · right
      intro i hi
      have := f.low i hi
      have := f.high i hi
      omega
  · rintro (h | h) <;> unfold Arrow.last Arrow.first <;> rw [h,h] <;> decide

theorem endpoints (e : G.E) (f : Arrow m 1) (h : boundary.has f) :
    sectionOf (single (G := G) e) f =
      constant (G := G) (if f.first = 0 then G.src e else G.tgt e) m := by
  have eq : f.span = 0 := Nat.eq_zero_of_le_zero h
  obtain ⟨v,hv⟩ := (constant_iff (sectionOf (single (G := G) e) f)).mp (Nat.le_of_eq eq)
  have a := congrArg (fun x : Chain G m => x.walk.vertex 0 (Nat.zero_le _)) hv
  change v = (if f.first + 0 = 0 then G.src e else G.tgt e) at a
  exact hv.symm.trans (congrArg (fun u => constant (G := G) u m) a)

/-- Attachment of the 1-globes along their two vertices. The endpoints
lemma identifies the gluing on each boundary section even for loops. -/
def attach_generators (G : Graph) :
    Attachment G.objects G.generators boundary (full (simplex 1)) G.E where
  maps e := chart (single (G := G) e)
  old := (G.cells.step 0).old
  land e := (G.cells.step 0).land (single (G := G) e)
  boundary e := (G.cells.step 0).boundary (single (G := G) e)
  cover x h a := by
    obtain ⟨p,f,t,eq⟩ := (G.cells.step 0).cover x h a
    exact ⟨p.edge 0 (by decide), f, t, (congrArg (fun w : G.Walk 1 => (chart w).app f) (single_unique p)).trans eq⟩
  separate i j x y h k a b eq := by
    obtain ⟨e,d⟩ := (G.cells.step 0).separate (single (G := G) i) (single (G := G) j)
      x y h k a b eq
    exact ⟨congrArg (fun w : G.Walk 1 => w.edge 0 (by decide)) e,d⟩

/-- The one-dimensional comparison, including an explicit description of
the pushout and the certificate for the inclusion into the entire nerve. -/
theorem pasting (G : Graph) :
    Nonempty (Attachment G.objects G.generators boundary (full (simplex 1)) G.E) ∧
    Segal G.nerve G.generators (full G.nerve) :=
  ⟨⟨attach_generators G⟩, generated G.cells⟩

end Graph
end WeakUnits.Pasting
