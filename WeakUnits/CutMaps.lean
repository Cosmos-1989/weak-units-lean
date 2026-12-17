module
public import WeakUnits.Padding

@[expose] public section

/-!
# Order homotopy on the posets of flags

The two cut changes of the unary padding lemma give a zigzag on
**flags ordered by refinement**. A pointwise inequality on cuts does
not in general give an inclusion of their image flags. We instead
change one rank at a time. Successive images have a common refinement
given by their union, naturally in every old flag.

The cut data here are those of `Padding.Frame`, projected away from
protected arm stacks. The construction establishes a combinatorial
nullhomotopy on this projection. It does not supply pure factors with
specified labels or a schedule of operations on protected arms.
-/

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

variable {X Y Z : Thin}

/-- An inequality of functors is a natural transformation by thinness. -/
def Below (f g : Map X Y) : Prop := ∀ x, Y.le (f.app x) (g.app x)

/-- An order homotopy is a finite zigzag of natural transformations. -/
inductive Zigzag : Map X Y → Map X Y → Prop where
  | up {f g} : Below f g → Zigzag f g
  | reverse {f g} : Zigzag f g → Zigzag g f
  | join {f g h} : Zigzag f g → Zigzag g h → Zigzag f h

/-- Constant functor. -/
def constant (X : Thin) {Y : Thin} (y : Y.Obj) : Map X Y :=
  ⟨fun _ => y, fun _ => Y.refl y⟩

/-- Composition, in the order in which the functors are applied. -/
def thenMap (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨fun x => g.app (f.app x), fun a => g.mono (f.mono a)⟩

theorem whisker {f g : Map X Y} (p : Zigzag f g) (h : Map Y Z) :
    Zigzag (thenMap f h) (thenMap g h) := by
  induction p with
  | up a => exact .up (fun i => h.mono (a i))
  | reverse _ ih => exact .reverse ih
  | join _ _ ih jh => exact .join ih jh

/-- Nonempty finite chains, represented by their support. A support
removes repetitions when a switch gives a degenerate simplex. -/
structure Face (X : Thin) where
  has : X.Obj → Prop
  nonempty : ∃ x, has x
  finite : ∃ xs : List X.Obj, ∀ x, has x ↔ x ∈ xs
  chain : ∀ {x y}, has x → has y → X.le x y ∨ X.le y x

/-- Refinement is inclusion of supports. -/
def flags (X : Thin) : Thin where
  Obj := Face X
  le a b := ∀ x, a.has x → b.has x
  refl _ _ := id
  trans h k x a := k x (h x a)

theorem face_eq {a b : Face X} (h : ∀ x, a.has x ↔ b.has x) : a = b := by
  cases a
  cases b
  have e := funext fun x => propext (h x)
  dsimp only at e
  cases e
  rfl

/-- The one-vertex flag. -/
def vertex {X : Thin} (x : X.Obj) : Face X where
  has y := x = y
  nonempty := ⟨x, rfl⟩
  finite := ⟨[x], fun y => by simp [eq_comm]⟩
  chain := by
    rintro _ _ rfl rfl
    exact Or.inl (X.refl _)

/-- The image flag of a monotone map. -/
def image (f : Map X Y) (s : Face X) : Face Y where
  has y := ∃ x, s.has x ∧ f.app x = y
  nonempty := by
    obtain ⟨x,h⟩ := s.nonempty
    exact ⟨f.app x, x, h, rfl⟩
  finite := by
    obtain ⟨xs,h⟩ := s.finite
    exact ⟨xs.map f.app, fun y => by simp only [List.mem_map, h]⟩
  chain := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact Or.imp (fun a => f.mono a) (fun a => f.mono a) (s.chain hx hy)

/-- Pass a functor to flags. Image preserves refinement. -/
def onFlags (f : Map X Y) : Map (flags X) (flags Y) where
  app s := image f s
  mono := by
    rintro _ _ h _ ⟨x, hx, rfl⟩
    exact ⟨x, h x hx, rfl⟩

theorem map_eq {f g : Map X Y} (h : ∀ x, f.app x = g.app x) : f = g := by
  cases f
  cases g
  have e := funext h
  dsimp only at e
  cases e
  rfl

theorem flags_constant (X : Thin) (y : Y.Obj) :
    onFlags (constant X y) = constant (flags X) (Y := flags Y) (vertex y) := by
  apply map_eq
  intro s
  apply face_eq
  intro b
  obtain ⟨a,ha⟩ := (show Face X from s).nonempty
  exact ⟨fun ⟨_, _, e⟩ => e, fun h => ⟨a, ha, h⟩⟩

/-- Cross-comparability allows the union of the images of each flag. -/
def Contiguous (f g : Map X Y) : Prop :=
  ∀ {x y}, (X.le x y ∨ X.le y x) →
    Y.le (f.app x) (g.app y) ∨ Y.le (g.app y) (f.app x)

/-- Union of two cross-comparable image flags. -/
def both {f g : Map X Y} (c : Contiguous f g) (s : Face X) : Face Y where
  has z := (image f s).has z ∨ (image g s).has z
  nonempty := by
    obtain ⟨z,hz⟩ := (image f s).nonempty
    exact ⟨z, Or.inl hz⟩
  finite := by
    obtain ⟨xs,h⟩ := (image f s).finite
    obtain ⟨ys,k⟩ := (image g s).finite
    exact ⟨xs ++ ys, fun z => by rw [List.mem_append, h, k]⟩
  chain := by
    rintro _ _ (a | a) (b | b)
    · exact (image f s).chain a b
    · obtain ⟨x,hx,rfl⟩ := a
      obtain ⟨y,hy,rfl⟩ := b
      exact c (s.chain hx hy)
    · obtain ⟨x,hx,rfl⟩ := a
      obtain ⟨y,hy,rfl⟩ := b
      exact Or.symm (c (s.chain hy hx))
    · exact (image g s).chain a b

/-- The union construction is functorial for inclusion of any two flags. -/
def refineBoth {f g : Map X Y} (c : Contiguous f g) : Map (flags X) (flags Y) where
  app := both c
  mono := fun h x q => Or.imp ((onFlags f).mono h x) ((onFlags g).mono h x) q

theorem contiguous_zigzag {f g : Map X Y} (c : Contiguous f g) :
    Zigzag (onFlags f) (onFlags g) :=
  Zigzag.join (g := refineBoth c) (.up fun _ _ h => Or.inl h)
    (.reverse (.up fun _ _ h => Or.inr h))

/-- A height function on a bounded graded source. -/
structure Rank (X : Thin) where
  atCut : X.Obj → Nat
  bound : Nat
  pos : ∀ x, 0 < atCut x
  le : ∀ x, atCut x ≤ bound
  strict : ∀ {x y}, X.le x y → x ≠ y → atCut x < atCut y

variable {f g : Map X Y}

theorem rank_mono (r : Rank X) {x y} (h : X.le x y) : r.atCut x ≤ r.atCut y := by
  by_cases e : x = y
  · exact Nat.le_of_eq (congrArg _ e)
  exact Nat.le_of_lt (r.strict h e)

/-- First use f on ranks at most k, then g on the higher ranks. -/
def switch (r : Rank X) (h : Below f g) (k : Nat) : Map X Y where
  app x := if r.atCut x ≤ k then f.app x else g.app x
  mono := by
    intro x y e
    have a := rank_mono r e
    split <;> split
    · exact f.mono e
    · exact Y.trans (h x) (g.mono e)
    · omega
    · exact g.mono e

theorem adjacent (r : Rank X) (h : Below f g) (k : Nat) :
    Contiguous (switch r h k) (switch r h (k+1)) := by
  intro x y e
  simp only [switch]
  split <;> split
  · exact Or.imp (fun a => f.mono a) (fun a => f.mono a) e
  · left
    rcases e with a | a
    · exact Y.trans (h x) (g.mono a)
    · have := rank_mono r a
      omega
  · right
    rcases e with a | a
    · by_cases b : x = y
      · subst y
        exact h x
      · have := r.strict a b
        omega
    · exact Y.trans (h y) (g.mono a)
  · exact Or.imp (fun a => g.mono a) (fun a => g.mono a) e

/-- Subdivision carries a comparison to a zigzag, by induction on ranks. -/
theorem subdivide (r : Rank X) (h : Below f g) : Zigzag (onFlags f) (onFlags g) := by
  have p (n : Nat) : Zigzag (onFlags (switch r h n)) (onFlags (switch r h 0)) := by
    induction n with
    | zero => exact .up fun s => (flags Y).refl _
    | succ k ih => exact .join (.reverse (contiguous_zigzag (adjacent r h k))) ih
  have e : switch r h r.bound = f := map_eq fun x => ite_eq_left (r.le x)
  have d : switch r h 0 = g := map_eq fun x => ite_eq_right (Nat.not_le_of_lt (r.pos x))
  have q := p r.bound
  rw [e, d] at q
  exact q

open WeakUnits.Padding

variable {B W : Type} (F : Frame B W)

/-- The strict flag relation is transitive. A wire at both ends of
a nested triple would cross the middle cut as well. -/
theorem flag_trans {F : Frame B W} {x y z : Cut F} (a : Flag F x y) (b : Flag F y z) :
    Flag F x z where
  grows := Nat.lt_trans a.grows b.grows
  incl i h := b.incl i (a.incl i h)
  pure w hx hz := a.pure w hx ⟨a.incl _ hx.1, fun e => hz.2 (b.incl _ e)⟩

/-- Old cuts with the reflexive closure of proper flag precedence. -/
def source : Thin where
  Obj := Cut F
  le x y := x = y ∨ Flag F x y
  refl _ := Or.inl rfl
  trans := by
    rintro _ _ _ (rfl | a) b
    · exact b
    rcases b with rfl | b
    · exact Or.inr a
    · exact Or.inr (flag_trans a b)

/-- Every proper cut has positive rank smaller than the old box count. -/
def grading : Rank (source F) where
  atCut x := x.i
  bound := F.r
  pos x := x.pos
  le x := Nat.le_of_lt x.proper
  strict h ne := (Or.resolve_left h ne).grows

/-- Only legal slices enter the target. The step relation is a preorder,
since data away from a crossing wire need not be visible to a step. -/
def target : Thin where
  Obj := {s : Slice B W // Legal F s}
  le s t := Step F s.val t.val
  refl _ := Or.inl rfl
  trans := step_trans

/-- Construct a functor by checking only strict source comparisons. -/
def cutMap (k : Cut F → Slice B W) (leg : ∀ x, Legal F (k x))
    (m : ∀ {x y}, Flag F x y → Before F (k x) (k y)) : Map (source F) (target F) where
  app x := ⟨k x, leg x⟩
  mono := by
    rintro x y (rfl | a)
    · exact Or.inl rfl
    · exact Or.inr (m a)

/-- The initial map to midpoint cuts on padded wires. -/
def midpoint : Map (source F) (target F) :=
  cutMap F (old F) old_legal old_flag

/-- First operation, removing β. -/
noncomputable def removeLast : Map (source F) (target F) :=
  cutMap F (lower F) lower_legal lower_flag

/-- Second operation, adding α. -/
noncomputable def insertFirst : Map (source F) (target F) :=
  cutMap F (raiseCut F) raise_legal raise_flag

/-- The final constant value. -/
def tip : (target F).Obj := ⟨cone F, cone_legal F⟩

/-- Three natural transformations before passage to flags. -/
theorem transformations :
    Below (removeLast F) (midpoint F) ∧
    Below (removeLast F) (insertFirst F) ∧
    Below (constant (source F) (tip F)) (insertFirst F) :=
  ⟨fun x => lower_switch x, fun x => raise_switch x, fun x => Or.inr (cone_before x)⟩

/-- The midpoint map on flags ordered by refinement is order homotopic
to the constant singleton flag at the cone. -/
theorem null_flag_map :
    Zigzag (onFlags (midpoint F))
      (constant (flags (source F)) (Y := flags (target F)) (vertex (tip F))) := by
  obtain ⟨a,b,c⟩ := transformations F
  rw [← flags_constant]
  exact .join (.reverse (subdivide (grading F) a))
    (.join (subdivide (grading F) b) (.reverse (subdivide (grading F) c)))

/-- Every further monotone image of the padded flag category yields
the same nullhomotopy after pullback to the old flags. -/
theorem null_composite (k : Map (flags (target F)) Z) :
    Zigzag (thenMap (onFlags (midpoint F)) k)
      (constant (flags (source F)) (Y := Z) (k.app (vertex (tip F)))) :=
  whisker (null_flag_map F) k

theorem refinement_antisymm {P : Thin} {a b : (flags P).Obj}
    (h : (flags P).le a b) (k : (flags P).le b a) : a = b :=
  face_eq fun x => ⟨h x, k x⟩

namespace Nerve

/-- The ordinal [n] indexing an n-simplex. -/
def ordinal (n : Nat) : Thin where
  Obj := Fin (n+1)
  le i j := i ≤ j
  refl i := Fin.le_refl i
  trans := Fin.le_trans

/-- Order model of the simplicial interval. A simplex consists of an
initial string of false vertices followed by a string of true vertices. -/
def interval : Thin where
  Obj := Bool
  le i j := i = true → j = true
  refl _ := id
  trans a b := fun e => b (a e)

/-- An n-simplex of the nerve of a thin category. -/
abbrev Simplex (X : Thin) (n : Nat) := Map (ordinal n) X

/-- The degreewise maps of a simplicial morphism, with naturality under
all monotone reindexings, including faces and degeneracies. -/
structure Simplicial (X Y : Thin) where
  act : ∀ {n}, Simplex X n → Simplex Y n
  natural : ∀ {m n} (a : Map (ordinal m) (ordinal n)) (s : Simplex X n),
    act (thenMap a s) = thenMap a (act s)

/-- Apply a functor to every vertex. -/
def nerve (f : Map X Y) : Simplicial X Y where
  act s := thenMap s f
  natural _ _ := rfl

/-- A simplicial homotopy is a simplicial morphism on the product
with the interval, with both prescribed endpoints. -/
structure Prism (f g : Simplicial X Y) where
  fill : ∀ {n}, Simplex X n → Simplex interval n → Simplex Y n
  natural : ∀ {m n} (a : Map (ordinal m) (ordinal n))
    (s : Simplex X n) (t : Simplex interval n),
    fill (thenMap a s) (thenMap a t) = thenMap a (fill s t)
  first : ∀ {n} (s : Simplex X n),
    fill s (constant (ordinal n) (Y := interval) false) = f.act s
  last : ∀ {n} (s : Simplex X n),
    fill s (constant (ordinal n) (Y := interval) true) = g.act s

/-- A natural transformation acts on the product with the simplicial
interval by using f before the switch and g afterwards. -/
def interpolate {f g : Map X Y} (h : Below f g) {n : Nat} (s : Simplex X n)
    (t : Simplex interval n) : Simplex Y n where
  app i := if (show Bool from t.app i) = true then g.app (s.app i) else f.app (s.app i)
  mono := by
    intro i j a
    have hij := s.mono a
    split <;> split
    · exact g.mono hij
    · rename_i hi hj
      exact (hj (t.mono a hi)).elim
    · exact Y.trans (h _) (g.mono hij)
    · exact f.mono hij

/-- Explicit simplicial homotopy on nerves induced by a comparison. -/
def comparison {f g : Map X Y} (h : Below f g) : Prism (nerve f) (nerve g) where
  fill := interpolate h
  natural _ _ _ := rfl
  first _ := map_eq fun _ => rfl
  last _ := map_eq fun _ => rfl

/-- Equivalence generated by simplicial homotopies. -/
inductive Homotopic : Simplicial X Y → Simplicial X Y → Prop where
  | prism {f g : Simplicial X Y} : Prism f g → Homotopic f g
  | reverse {f g : Simplicial X Y} : Homotopic f g → Homotopic g f
  | join {f g h : Simplicial X Y} : Homotopic f g → Homotopic g h → Homotopic f h

theorem homotopic {f g : Map X Y} (h : Zigzag f g) :
    Homotopic (nerve f) (nerve g) := by
  induction h with
  | up a => exact .prism (comparison a)
  | reverse _ ih => exact .reverse ih
  | join _ _ ih jh => exact .join ih jh

end Nerve

open Nerve

/-- In all simplicial degrees, the nerve of the midpoint functor on
finite nonempty flags is connected to the nerve of a constant functor
by a finite zigzag of simplicial homotopies. -/
theorem null_flag_nerve :
    Homotopic (nerve (onFlags (midpoint F)))
      (nerve (constant (flags (source F)) (Y := flags (target F)) (vertex (tip F)))) :=
  homotopic (null_flag_map F)

end WeakUnits.CutMaps
