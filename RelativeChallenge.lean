module
public import Std

@[expose] public section

/-!
# Relative boundary filling with well-founded auxiliary dependencies

The extension argument from §11 of Sun, *Strict composition and weak units
in dimension four*, in an abstract tower of simplicial sets. Each object of
the dependency order may represent a word with its ambient source and maps.
A substitution need only supply a lift over some vertex of the matching
space, given lower data on a possibly different family. The target
conclusion concerns every vertex and every boundary in every degree.
Constructing such a tower from the pure nerve lies outside these claims.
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

/-- Constant functor. -/
def constant (X : Thin) {Y : Thin} (y : Y.Obj) : Map X Y :=
  ⟨fun _ => y, fun _ => Y.refl y⟩

/-- Composition, in the order in which the functors are applied. -/
def thenMap (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨fun x => g.app (f.app x), fun a => g.mono (f.mono a)⟩

namespace Nerve

/-- The ordinal [n] indexing an n-simplex. -/
def ordinal (n : Nat) : Thin where
  Obj := Fin (n+1)
  le i j := i ≤ j
  refl i := Fin.le_refl i
  trans := Fin.le_trans

end Nerve
end WeakUnits.CutMaps

namespace WeakUnits.Relative

open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve

/-- An ordinal map in the simplex category. -/
abbrev Op (m n : Nat) := Map (ordinal m) (ordinal n)

/-- A simplex of the boundary of the standard n-simplex misses a vertex. -/
def Proper {k n} (a : Op k n) : Prop := ∃ i, ∀ j, a.app j ≠ i

/-- Boundary simplices remain boundary simplices under all reindexings. -/
theorem Proper.pre {m k n} {a : Op k n} (h : Proper a) (b : Op m k) :
    Proper (thenMap b a) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun j => hi (b.app j)⟩

/-- The ith vertex of the standard n-simplex. -/
def vertex {n} (i : Fin (n+1)) : Op 0 n :=
  constant (ordinal 0) (Y := ordinal n) i

/-- The identity ordinal map. -/
def ident (n) : Op n n := ⟨id,fun h => h⟩

/-- A simplicial set with arbitrary monotone reindexings. -/
structure Space where
  obj : Nat → Type
  pull : ∀ {k n}, Op k n → obj n → obj k
  unit : ∀ {n} (z : obj n), pull (ident n) z = z
  comp : ∀ {j k n} (a : Op j k) (b : Op k n) (z : obj n),
    pull a (pull b z) = pull (thenMap a b) z

/-- A map out of the simplicial boundary, with all naturality equations. -/
structure Boundary (S : Space) (n : Nat) where
  atFace : ∀ {k} (a : Op k n), Proper a → S.obj k
  natural : ∀ {m k} (a : Op k n) (h : Proper a) (b : Op m k),
    S.pull b (atFace a h) = atFace (thenMap b a) (h.pre b)

/-- A filler realizes every face of the prescribed boundary. -/
def Fills {S : Space} {n} (b : Boundary S n) (z : S.obj n) : Prop :=
  ∀ {k} (a : Op k n) (h : Proper a), S.pull a z = b.atFace a h

/-- A trivial fibration to the point in the boundary lifting formulation. -/
def Acyclic (S : Space) : Prop :=
  ∀ n (b : Boundary S n), ∃ z, Fills b z

/-- Select the value at either endpoint of an interval. -/
def pick {Z : Type} (i : Fin 2) (x y : Z) : Z := if i = 0 then x else y

/-- A boundary of dimension one consists of its two endpoints. -/
def endpoints {S : Space} (x y : S.obj 0) : Boundary S 1 where
  atFace {k} a _ :=
    S.pull (constant (ordinal k) (Y := ordinal 0) (0 : Fin 1))
      (pick (a.app (0 : Fin (k+1))) x y)
  natural {m k} a h b := by
    rw [S.comp]
    have same : a.app (0 : Fin (k+1)) = (thenMap b a).app (0 : Fin (m+1)) := by
      obtain ⟨i,hi⟩ := h
      have l : (a.app (0 : Fin (k+1)) : Fin 2) ≠ i := hi _
      have r : ((thenMap b a).app (0 : Fin (m+1)) : Fin 2) ≠ i := hi _
      change (_ : Fin 2) = _
      have aux (x y i : Fin 2) (l : x ≠ i) (r : y ≠ i) : x = y := by omega
      exact aux _ _ _ l r
    rw [same]
    rfl

/-- Dependencies are transitive. A larger well-founded relation also
orders auxiliary terms needed after changing a source alphabet. -/
structure Order (W : Type) where
  factor : W → W → Prop
  trans : ∀ {u v w}, factor u v → factor v w → factor u w
  earlier : W → W → Prop
  wf : WellFounded earlier
  smaller : ∀ {v w}, factor v w → earlier v w

variable {W : Type} {I : Order W}

/-- A family closed under proper factors. -/
structure Family (I : Order W) where
  has : W → Prop
  closed : ∀ {v w}, I.factor v w → has w → has v

/-- The family of strict predecessors of a single word. -/
def factors (I : Order W) (w : W) : Family I :=
  ⟨fun v => I.factor v w,fun h k => I.trans h k⟩

/-- The values over all lower labels. -/
abbrev Previous (I : Order W) (X : W → Type) (w : W) :=
  ∀ v, I.factor v w → X v

/-- Extension data for one fixed generator path. A choice in an n-simplex
can be constrained by all choices on proper factors. Such constraints are
stable under every simplicial operator. -/
structure Tower (I : Order W) where
  cell : W → Space
  allow : ∀ w {n}, Previous I (fun v => (cell v).obj n) w → (cell w).obj n → Prop
  stable : ∀ {w k n} (a : Op k n) {s : Previous I (fun v => (cell v).obj n) w}
    {x : (cell w).obj n}, allow w s x →
    allow w (fun v h => (cell v).pull a (s v h)) ((cell w).pull a x)

namespace Tower

variable (T : Tower I) {A B : Family I}

/-- A section on A is a simultaneous solution of all attachment equations. -/
structure Section (A : Family I) (n : Nat) where
  val : ∀ w, A.has w → (T.cell w).obj n
  good : ∀ w (h : A.has w), T.allow w (fun v e => val v (A.closed e h)) (val w h)

/-- Two sections agreeing at every index are equal. -/
theorem section_eq {n} {s t : T.Section A n} (h : ∀ w hw, s.val w hw = t.val w hw) : s = t := by
  cases s
  cases t
  have e := funext fun w => funext (h w)
  dsimp only at e
  cases e
  rfl

/-- The simplicial set of sections of a partial comparison problem. -/
def solutions (A : Family I) : Space where
  obj := T.Section A
  pull a s := ⟨fun w h => (T.cell w).pull a (s.val w h),fun w h => T.stable a (s.good w h)⟩
  unit _ := T.section_eq (fun w _ => (T.cell w).unit _)
  comp _ _ _ := T.section_eq (fun w _ => (T.cell w).comp _ _ _)

/-- Restrict the compatible choices to a smaller closed family. -/
def restrict (incl : ∀ w, A.has w → B.has w) {n} (s : T.Section B n) : T.Section A n :=
  ⟨fun w h => s.val w (incl w h),fun w h => s.good w (incl w h)⟩

/-- A single matching map admits lifts against all boundary inclusions.
This is a relative lifting statement over varying lower simplices. -/
def LocalLift (w : W) : Prop :=
  ∀ {n} (s : T.Section (factors I w) n) (b : Boundary (T.cell w) n),
    (∀ {k} (a : Op k n) (e : Proper a),
      T.allow w (fun v h => (T.cell v).pull a (s.val v h)) (b.atFace a e)) →
    ∃ x, T.allow w s.val x ∧ Fills b x

/-- Lifting property for restriction from B to A. -/
def RelativeLift (incl : ∀ w, A.has w → B.has w) : Prop :=
  ∀ {n} (s : T.Section A n) (b : Boundary (T.solutions B) n),
    (∀ {k} (a : Op k n) (h : Proper a),
      T.restrict incl (b.atFace a h) = (T.solutions A).pull a s) →
    ∃ t : T.Section B n, T.restrict incl t = s ∧ Fills b t

/-- Boundary lifting for arbitrary, possibly transfinite systems of
attachments over an already chosen section. No lift is required inside A. -/
theorem lift (incl : ∀ w, A.has w → B.has w)
    (localAt : ∀ w, B.has w → ¬ A.has w → T.LocalLift w) : T.RelativeLift incl := by sorry

/-- The matching map has a lift over some vertex. -/
def Seed (w : W) : Prop :=
  ∃ s : T.Section (factors I w) 0, ∃ z, T.allow w s.val z

/-- Lifts of single edges from a chosen initial vertex. -/
def EdgeLift (w : W) : Prop :=
  ∀ (p : T.Section (factors I w) 1) (z : (T.cell w).obj 0),
    T.allow w (fun v h => (T.cell v).pull (vertex 0) (p.val v h)) z →
    ∃ t, T.allow w p.val t ∧ (T.cell w).pull (vertex 0) t = z

/-- Relative boundary lifting in positive degrees. This alone permits
the empty extension space, even over a point. -/
def PositiveLift (w : W) : Prop :=
  ∀ {n} (s : T.Section (factors I w) (n+1)) (b : Boundary (T.cell w) (n+1)),
    (∀ {k} (a : Op k (n+1)) (e : Proper a),
      T.allow w (fun v h => (T.cell v).pull a (s.val v h)) (b.atFace a e)) →
    ∃ x, T.allow w s.val x ∧ Fills b x

/-- The extra source in a substitution needs labels only on the proper
factors of the padded word. The whole padded word need not be earlier
and its extension is never used. -/
structure Substitutions where
  needed : W → Family I
  decreases : ∀ w v, (needed w).has v → I.earlier v w
  substitute : ∀ w, T.Section (needed w) 0 → T.Seed w

/-- Contractibility together with lifting relative to any smaller
factor-closed family. -/
theorem simultaneous (data : T.Substitutions)
    (edge : ∀ w, T.EdgeLift w) (pos : ∀ w, T.PositiveLift w) :
    (∀ D : Family I, Acyclic (T.solutions D)) ∧
    (∀ C D : Family I, ∀ incl : ∀ w, C.has w → D.has w, T.RelativeLift incl) := by sorry

/-- The constant simplex at a vertex in the section space. -/
def degenerate (x : T.Section A 0) (n) : T.Section A n :=
  (T.solutions A).pull (constant (ordinal n) (Y := ordinal 0) (0 : Fin 1)) x

/-- Every reindexing of a constant simplex is constant at the same vertex. -/
theorem degenerate_pull {n k} (x : T.Section A 0) (a : Op k n) :
    (T.solutions A).pull a (T.degenerate x n) = T.degenerate x k := by
  exact (T.solutions A).comp a (constant (ordinal n) (Y := ordinal 0) (0 : Fin 1)) x

/-- Fix the actual comparison on a smaller closed family. In positive
degrees it must remain its constant simplex, including all degeneracies. -/
def fibre (incl : ∀ w, A.has w → B.has w) (x : T.Section A 0) : Space where
  obj n := {s : T.Section B n // T.restrict incl s = T.degenerate x n}
  pull a s := ⟨(T.solutions B).pull a s.val,
    (congrArg ((T.solutions A).pull a) s.property).trans (T.degenerate_pull x a)⟩
  unit _ := Subtype.ext ((T.solutions B).unit _)
  comp _ _ _ := Subtype.ext ((T.solutions B).comp _ _ _)

/-- Trivial boundary lifting descends to each fixed strict fibre. -/
theorem fixed {incl : ∀ w, A.has w → B.has w} (h : T.RelativeLift incl) (x : T.Section A 0) :
    Acyclic (T.fibre incl x) := by sorry

end Tower
end WeakUnits.Relative
