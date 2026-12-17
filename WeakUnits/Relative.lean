module

public import WeakUnits.CutMaps

@[expose] public section

/-!
# Relative extension along proper factors

The simplicial induction in §11 concerns an arbitrary family of words
closed under all proper factors. The simplices of a section consist of
compatible choices on those words. A local condition may depend on every
proper factor, including those not obtainable as binary subexpressions.
The induction below works for any well-founded bound on such dependencies.
It deals with limit stages without assuming a last stage or finite height.

The conclusion is the right lifting property for the inclusions of every
simplicial boundary (including the empty one). The attachment and
obstruction hypotheses are separate from this inverse-limit argument.
-/

namespace WeakUnits.Relative

open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve

/-- An ordinal map in the simplex category. -/
abbrev Op (m n : Nat) := Map (ordinal m) (ordinal n)

/-- A simplex of the boundary of the standard n-simplex misses a vertex. -/
def Proper {k n} (a : Op k n) : Prop := ∃ i, ∀ j, a.app j ≠ i

theorem Proper.pre {m k n} {a : Op k n} (h : Proper a) (b : Op m k) :
    Proper (thenMap b a) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun j => hi (b.app j)⟩

def vertex {n} (i : Fin (n+1)) : Op 0 n :=
  constant (ordinal 0) (Y := ordinal n) i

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

def Fills {S : Space} {n} (b : Boundary S n) (z : S.obj n) : Prop :=
  ∀ {k} (a : Op k n) (h : Proper a), S.pull a z = b.atFace a h

/-- A trivial fibration to the point in the boundary lifting formulation. -/
def Acyclic (S : Space) : Prop :=
  ∀ n (b : Boundary S n), ∃ z, Fills b z

theorem noFace {k} {a : Op k 0} (h : Proper a) : False := by
  obtain ⟨i,hi⟩ := h
  exact hi (0 : Fin (k+1)) (Subsingleton.elim (α := Fin 1) _ _)

def empty (S : Space) : Boundary S 0 where
  atFace _ h := (noFace h).elim
  natural _ h _ := (noFace h).elim

theorem Acyclic.inhabited {S : Space} (h : Acyclic S) : Nonempty (S.obj 0) :=
  ⟨(h 0 (empty S)).choose⟩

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

theorem Acyclic.path {S : Space} (h : Acyclic S) (x y : S.obj 0) :
    ∃ z : S.obj 1, S.pull (vertex 0) z = x ∧ S.pull (vertex 1) z = y := by
  obtain ⟨z,hz⟩ := h 1 (endpoints x y)
  have h₀ : Proper (vertex (n := 1) 0) := ⟨(1 : Fin 2),fun _ => by exact (by decide : (0 : Fin 2) ≠ 1)⟩
  have h₁ : Proper (vertex (n := 1) 1) := ⟨(0 : Fin 2),fun _ => by exact (by decide : (1 : Fin 2) ≠ 0)⟩
  have e : constant (ordinal 0) (Y := ordinal 0) (0 : Fin 1) = ident 0 :=
    map_eq (fun _ => Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨z,(hz _ h₀).trans ?_,(hz _ h₁).trans ?_⟩
  · change S.pull (constant _ (Y := ordinal 0) (0 : Fin 1)) x = x
    rw [e,S.unit]
  · change S.pull (constant _ (Y := ordinal 0) (0 : Fin 1)) y = y
    rw [e,S.unit]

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

def factors (I : Order W) (w : W) : Family I :=
  ⟨fun v => I.factor v w,fun h k => I.trans h k⟩

def whole (I : Order W) : Family I := ⟨fun _ => True,fun _ _ => trivial⟩

/-- The values over all lower labels. -/
abbrev Previous (I : Order W) (X : W → Type) (w : W) :=
  ∀ v, I.factor v w → X v

def below {X : W → Type} {w : W} (s : Previous I X w)
    {v : W} (h : I.factor v w) : Previous I X v :=
  fun u e => s u (I.trans e h)

/-- Realize local choices with overlapping, transitive dependencies.
The local rule is required only on compatible lower tuples. The optional
values in the recursion are used to avoid an inhabitedness assumption
on any of the input types. -/
theorem glue (I : Order W) (X : W → Type)
    (ok : ∀ w, Previous I X w → X w → Prop)
    (step : ∀ w (s : Previous I X w),
      (∀ v (h : I.factor v w), ok v (below s h) (s v h)) → ∃ x, ok w s x) :
    ∃ f : ∀ w, X w, ∀ w, ok w (fun v _ => f v) (f w) := by
  classical
  let valid (w : W) (g : ∀ v, I.earlier v w → Option (X v)) (x : X w) :=
    ∃ s : Previous I X w, (∀ v (h : I.factor v w), g v (I.smaller h) = some (s v h)) ∧ ok w s x
  let choose (w : W) (g : ∀ v, I.earlier v w → Option (X v)) : Option (X w) :=
    if h : ∃ x, valid w g x then some h.choose else none
  let f := I.wf.fix (C := fun w => Option (X w)) choose
  have good (w) : ∃ x, f w = some x ∧ valid w (fun v _ => f v) x := by
    induction w using I.wf.induction with
    | h w ih =>
      let s : Previous I X w := fun v e => (ih v (I.smaller e)).choose
      have hs (v) (e : I.factor v w) : f v = some (s v e) :=
        (ih v (I.smaller e)).choose_spec.1
      have compat (v) (e : I.factor v w) : ok v (below s e) (s v e) := by
        obtain ⟨t,ht,hk⟩ := (ih v (I.smaller e)).choose_spec.2
        have eq : t = below s e := by
          funext u k
          exact Option.some.inj ((ht u k).symm.trans (hs u (I.trans k e)))
        rw [← eq]
        exact hk
      obtain ⟨x,hx⟩ := step w s compat
      have ex : ∃ t, valid w (fun v _ => f v) t := ⟨x,s,hs,hx⟩
      refine ⟨ex.choose, ?_, ex.choose_spec⟩
      exact (I.wf.fix_eq choose w).trans (dite_eq_left ex)
  let t := fun w => (good w).choose
  refine ⟨t,fun w => ?_⟩
  obtain ⟨s,hs,hk⟩ := (good w).choose_spec.2
  have e : s = fun v _ => t v := by
    funext v h
    exact Option.some.inj ((hs v h).symm.trans (good v).choose_spec.1)
  rw [← e]
  exact hk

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

def restrict (incl : ∀ w, A.has w → B.has w) {n} (s : T.Section B n) : T.Section A n :=
  ⟨fun w h => s.val w (incl w h),fun w h => s.good w (incl w h)⟩

def component {n} (b : Boundary (T.solutions B) n) (w : W) (h : B.has w) :
    Boundary (T.cell w) n where
  atFace a e := (show T.Section B _ from b.atFace a e).val w h
  natural a e d := congrArg (fun s : T.Section B _ => s.val w h) (b.natural a e d)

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
    (localAt : ∀ w, B.has w → ¬ A.has w → T.LocalLift w) : T.RelativeLift incl := by
  classical
  intro n s b face
  let X (w : W) := B.has w → (T.cell w).obj n
  let ok (w : W) (p : Previous I X w) (x : X w) :=
    ∀ h : B.has w, T.allow w (fun v e => p v e (B.closed e h)) (x h) ∧
      Fills (T.component b w h) (x h) ∧ ∀ ha : A.has w, x h = s.val w ha
  have step (w : W) (p : Previous I X w)
      (prior : ∀ v (e : I.factor v w), ok v (below p e) (p v e)) : ∃ x, ok w p x := by
    by_cases h : B.has w
    · let q : T.Section (factors I w) n :=
        ⟨fun v e => p v e (B.closed e h),fun v e => (prior v e (B.closed e h)).1⟩
      by_cases ha : A.has w
      · refine ⟨fun _ => s.val w ha,fun hw => ⟨?_,?_,fun _ => rfl⟩⟩
        · have e : (fun v k => p v k (B.closed k hw)) =
              (fun v k => s.val v (A.closed k ha)) := by
            funext v k
            exact (prior v k (B.closed k hw)).2.2 (A.closed k ha)
          rw [e]
          exact s.good w ha
        · intro k a e
          exact (congrArg (fun z : T.Section A k => z.val w ha) (face a e)).symm
      · have agree {k} (a : Op k n) (e : Proper a) :
            T.allow w (fun v u => (T.cell v).pull a (q.val v u))
              ((T.component b w h).atFace a e) := by
          let t : T.Section B k := b.atFace a e
          have eq : (fun v u => (T.cell v).pull a (q.val v u)) =
              (fun v u => t.val v (B.closed u h)) := by
            funext v u
            exact (prior v u (B.closed u h)).2.1 a e
          exact (congrArg (fun p => T.allow w p (t.val w h)) eq).mpr (t.good w h)
        obtain ⟨z,hz,hb⟩ := localAt w h ha q (T.component b w h) agree
        exact ⟨fun _ => z,fun _ => ⟨hz,hb,fun e => (ha e).elim⟩⟩
    · exact ⟨fun e => (h e).elim,fun e => (h e).elim⟩
  obtain ⟨x,hx⟩ := glue I X ok step
  refine ⟨⟨x,fun w h => (hx w h).1⟩,T.section_eq (fun w h => (hx w (incl w h)).2.2 h),?_⟩
  intro k a e
  exact T.section_eq (fun w h => (hx w h).2.1 a e)

/-- A family with trivial local matching fibrations has a contractible
space of solutions, witnessed by fillers in every dimension. -/
theorem acyclic (localAt : ∀ w, B.has w → T.LocalLift w) :
    Acyclic (T.solutions B) := by
  let A : Family I := ⟨fun _ => False,fun _ h => h⟩
  let incl : ∀ w, A.has w → B.has w := fun _ h => False.elim h
  intro n b
  let s : T.Section A n := ⟨fun _ h => False.elim h,fun _ h => False.elim h⟩
  obtain ⟨t,_,h⟩ := T.lift incl (fun w hw _ => localAt w hw) s b
    (fun _ _ => T.section_eq (fun _ h => False.elim h))
  exact ⟨t,h⟩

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

/-- Move the extension obtained by substitution back to an arbitrarily
specified comparison on all proper factors. -/
theorem realign {w} (h : Acyclic (T.solutions (factors I w))) (edge : T.EdgeLift w)
    (seed : T.Seed w) (s : T.Section (factors I w) 0) :
    ∃ z, T.allow w s.val z := by
  obtain ⟨r,x,hx⟩ := seed
  obtain ⟨p,h₀,h₁⟩ := h.path r s
  let q : T.Section (factors I w) 1 := p
  have e (i : Fin 2) (t : T.Section (factors I w) 0)
      (a : (T.solutions (factors I w)).pull (vertex i) p = t) :
      (fun v u => (T.cell v).pull (vertex i) (q.val v u)) = t.val :=
    congrArg (fun z : T.Section (factors I w) 0 => z.val) a
  obtain ⟨y,hy,_⟩ := edge p x ((congrArg (fun z => T.allow w z x) (e 0 r h₀)).mpr hx)
  exact ⟨_,(congrArg (fun z => T.allow w z ((T.cell w).pull (vertex 1) y))
    (e 1 s h₁)).mp (T.stable (vertex 1) hy)⟩

/-- The extra source in a substitution needs labels only on the proper
factors of the padded word. The whole padded word need not be earlier
and its extension is never used. -/
structure Substitutions where
  needed : W → Family I
  decreases : ∀ w v, (needed w).has v → I.earlier v w
  substitute : ∀ w, T.Section (needed w) 0 → T.Seed w

/-- A single induction, simultaneous over different sources and changes
of alphabet. It includes words having an empty set of proper factors. -/
theorem local_lifts (data : T.Substitutions)
    (edge : ∀ w, T.EdgeLift w) (pos : ∀ w, T.PositiveLift w) (w : W) : T.LocalLift w := by
  induction w using I.wf.induction with
  | h w ih =>
    intro n s b boundary
    cases n with
    | succ n => exact pos w s b boundary
    | zero =>
      have aux : Acyclic (T.solutions (data.needed w)) :=
        T.acyclic (fun v e => ih v (data.decreases w v e))
      have old : Acyclic (T.solutions (factors I w)) :=
        T.acyclic (fun v e => ih v (I.smaller e))
      obtain ⟨t⟩ := aux.inhabited
      obtain ⟨z,hz⟩ := T.realign old (edge w) (data.substitute w t) s
      exact ⟨z,hz,fun _ e => (noFace e).elim⟩

/-- Contractibility together with lifting relative to any smaller
factor-closed family. -/
theorem simultaneous (data : T.Substitutions)
    (edge : ∀ w, T.EdgeLift w) (pos : ∀ w, T.PositiveLift w) :
    (∀ D : Family I, Acyclic (T.solutions D)) ∧
    (∀ C D : Family I, ∀ incl : ∀ w, C.has w → D.has w, T.RelativeLift incl) := by
  have h := T.local_lifts data edge pos
  exact ⟨fun _ => T.acyclic (fun w _ => h w),fun _ _ i => T.lift i (fun w _ _ => h w)⟩

/-- The constant simplex at a vertex in the section space. -/
def degenerate (x : T.Section A 0) (n) : T.Section A n :=
  (T.solutions A).pull (constant (ordinal n) (Y := ordinal 0) (0 : Fin 1)) x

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

theorem fixed {incl : ∀ w, A.has w → B.has w} (h : T.RelativeLift incl) (x : T.Section A 0) :
    Acyclic (T.fibre incl x) := by
  intro n b
  let faces : Boundary (T.solutions B) n :=
    ⟨fun a e => (b.atFace a e).val,
      fun a e d => congrArg (fun z : (T.fibre incl x).obj _ => z.val) (b.natural a e d)⟩
  obtain ⟨t,ht,hb⟩ := h (T.degenerate x n) faces
    (fun a e => (b.atFace a e).property.trans (T.degenerate_pull x a).symm)
  exact ⟨⟨t,ht⟩,fun a e => Subtype.ext (hb a e)⟩

end Tower

/-- Lexicographic order of branch count, protected count and total size.
At the other two levels one may use two leading zeros. -/
abbrev rankOrder := Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)

theorem rank_iff {b p t b' p' t' : Nat} :
    rankOrder.rel (b,p,t) (b',p',t') ↔
      b < b' ∨ b = b' ∧ (p < p' ∨ p = p' ∧ t < t') := by
  change Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) _ _ ↔ _
  simp only [Prod.lex_def]

def ordered (r : W → Nat × Nat × Nat) (dep : W → W → Prop)
    (trans : ∀ {u v w}, dep u v → dep v w → dep u w)
    (decrease : ∀ {v w}, dep v w → rankOrder.rel (r v) (r w)) : Order W where
  factor := dep
  trans := trans
  earlier := InvImage rankOrder.rel r
  wf := InvImage.wf r rankOrder.wf
  smaller := decrease

end WeakUnits.Relative
