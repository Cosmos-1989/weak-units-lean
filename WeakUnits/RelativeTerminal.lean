module

public import WeakUnits.Relative

@[expose] public section

/-!
# Terminal presentations and simplicial mapping spaces

If a subposet A contains a terminal object of C, precomposition
Map(NC,K) → Map(NA,K) has all relative boundary fillers. We use the
homotopy lifting property of a fibrant target K against the pushout
product of a monomorphism and the final-vertex inclusion into Δ[1].
No truncation assumption on K is needed. This covers the terminal-shape
step in dimension one, conditional on the mapping-space description
of the attachment and the stated Kan lifting property.
-/

namespace WeakUnits.Relative.Terminal
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve

/-- A subpresheaf of a simplicial set. -/
structure Part (X : Space) where
  holds : ∀ {k}, X.obj k → Prop
  stable : ∀ {m k} (a : Op m k) (x : X.obj k), holds x → holds (X.pull a x)

variable {X K : Space}

def endpoint (k : Nat) (b : Bool) : Simplex interval k := constant _ (Y := interval) b

/-- The simplicial homotopy lifting property of the map K → point.
The source X and subpresheaf are arbitrary. The prescribed endpoint
of the homotopy is its value at one. -/
def Fibrant (K : Space) : Prop :=
  ∀ (X : Space) (A : Part X)
    (f : ∀ {k}, X.obj k → K.obj k)
    (h : ∀ {k} (x : X.obj k), A.holds x → Simplex interval k → K.obj k),
    (∀ {m k} (a : Op m k) (x : X.obj k), K.pull a (f x) = f (X.pull a x)) →
    (∀ {m k} (a : Op m k) (x : X.obj k) (p : A.holds x) (t : Simplex interval k),
      K.pull a (h x p t) = h (X.pull a x) (A.stable a x p) (thenMap a t)) →
    (∀ {k} (x : X.obj k) (p : A.holds x), h x p (endpoint k true) = f x) →
    ∃ H : ∀ {k}, X.obj k → Simplex interval k → K.obj k,
      (∀ {m k} (a : Op m k) (x : X.obj k) (t : Simplex interval k),
        K.pull a (H x t) = H (X.pull a x) (thenMap a t)) ∧
      (∀ {k} (x : X.obj k) (p : A.holds x) (t : Simplex interval k), H x t = h x p t) ∧
      (∀ {k} (x : X.obj k), H x (endpoint k true) = f x)

/-- A homotopy from the identity on X which preserves A and ends
inside A. No retraction or pointwise fixing of A is required. -/
structure Deformation (A : Part X) where
  run : ∀ {k}, X.obj k → Simplex interval k → X.obj k
  natural : ∀ {m k} (a : Op m k) (x : X.obj k) (t : Simplex interval k),
    X.pull a (run x t) = run (X.pull a x) (thenMap a t)
  start : ∀ {k} (x : X.obj k), run x (endpoint k false) = x
  keep : ∀ {k} (x : X.obj k), A.holds x → ∀ t, A.holds (run x t)
  finish : ∀ {k} (x : X.obj k), A.holds (run x (endpoint k true))

theorem extend {A : Part X} (kan : Fibrant K) (d : Deformation A)
    (g : ∀ {k} (x : X.obj k), A.holds x → K.obj k)
    (nat : ∀ {m k} (a : Op m k) (x : X.obj k) (p : A.holds x),
      K.pull a (g x p) = g (X.pull a x) (A.stable a x p)) :
    ∃ F : ∀ {k}, X.obj k → K.obj k,
      (∀ {m k} (a : Op m k) (x : X.obj k), K.pull a (F x) = F (X.pull a x)) ∧
      (∀ {k} (x : X.obj k) (p : A.holds x), F x = g x p) := by
  have eq {k} {x y : X.obj k} (p : A.holds x) (q : A.holds y) (e : x = y) :
      g x p = g y q := by subst y; rfl
  let h {k} (x : X.obj k) (p : A.holds x) (t : Simplex interval k) :=
    g (d.run x t) (d.keep x p t)
  let f {k} (x : X.obj k) := g (d.run x (endpoint k true)) (d.finish x)
  obtain ⟨H,nh,hh,_⟩ := kan X A f h
    (fun a x => (nat a _ _).trans (eq _ _ (d.natural a x (endpoint _ true))))
    (fun a x _ t => (nat a _ _).trans (eq _ _ (d.natural a x t)))
    (fun _ _ => rfl)
  exact ⟨fun x => H x (endpoint _ false),fun a x => nh a x _,
    fun x p => (hh x p _).trans (eq _ _ (d.start x))⟩

variable {C : Thin} {n : Nat}

def All (P : C.Obj → Prop) {k} (s : Simplex C k) : Prop := ∀ i, P (s.app i)

theorem All.pre {P : C.Obj → Prop} {m k} {s : Simplex C k} (h : All P s)
    (a : Op m k) : All P (thenMap a s) := fun i => h (a.app i)

/-- An n-parameter family of maps from the nerve of a thin category. -/
structure Grid (C : Thin) (K : Space) (n : Nat) where
  run : ∀ {k}, Simplex C k → Op k n → K.obj k
  natural : ∀ {m k} (a : Op m k) (x : Simplex C k) (u : Op k n),
    K.pull a (run x u) = run (thenMap a x) (thenMap a u)

/-- An n-parameter family on the full subposet on P. -/
structure Partial (P : C.Obj → Prop) (K : Space) (n : Nat) where
  run : ∀ {k} (x : Simplex C k), All P x → Op k n → K.obj k
  natural : ∀ {m k} (a : Op m k) (x : Simplex C k) (p : All P x) (u : Op k n),
    K.pull a (run x p u) = run (thenMap a x) (p.pre a) (thenMap a u)

def maps (C : Thin) (K : Space) : Space where
  obj := Grid C K
  pull a f := ⟨fun x u => f.run x (thenMap u a),fun b x u => f.natural b x (thenMap u a)⟩
  unit _ := rfl
  comp _ _ _ := rfl

theorem grid_eq {f g : Grid C K n} (h : ∀ {k} (x : Simplex C k) u, f.run x u = g.run x u) :
    f = g := by
  cases f
  cases g
  have e := funext fun k => funext fun x => funext fun u => @h k x u
  dsimp only at e
  cases e
  rfl

def product (C : Thin) (n : Nat) : Space where
  obj k := Simplex C k × Op k n
  pull a x := (thenMap a x.1,thenMap a x.2)
  unit _ := rfl
  comp _ _ _ := rfl

/-- The union NA × Δ[n] ∪ NC × ∂Δ[n] inside NC × Δ[n]. -/
def union (P : C.Obj → Prop) (n : Nat) : Part (product C n) where
  holds z := All P z.1 ∨ Proper z.2
  stable a _ := Or.imp (fun h => h.pre a) (fun h => h.pre a)

variable {P : C.Obj → Prop}

/-- Contract the C-coordinate towards a terminal vertex. This preserves
the union even if the subposet contains many incomparable elements. -/
def contract (t : C.Obj) (top : ∀ x, C.le x t) (ht : P t) : Deformation (union P n) where
  run z u :=
    (interpolate (f := (⟨id,fun h => h⟩ : Map C C)) (g := constant C t) top z.1 u,z.2)
  natural _ _ _ := rfl
  start z := Prod.ext (map_eq fun _ => rfl) rfl
  keep z h u := by
    cases h with
    | inr h => exact Or.inr h
    | inl h =>
      apply Or.inl
      intro i
      change P (if (show Bool from u.app i) = true then t else z.1.app i)
      split
      · exact ht
      · exact h i
  finish _ := Or.inl (fun _ => ht)


/-- Agreement of a map and a partial map on the full subposet. -/
def Extends (f : Grid C K n) (g : Partial P K n) : Prop :=
  ∀ {k} (x : Simplex C k) (p : All P x) (u : Op k n), f.run x u = g.run x p u

/-- Boundary compatibility over the given partial simplex. -/
def Agrees (b : Boundary (maps C K) n) (g : Partial P K n) : Prop :=
  ∀ {m k} (a : Op k n) (h : Proper a) (x : Simplex C m) (p : All P x) (u : Op m k),
    (show Grid C K k from b.atFace a h).run x u = g.run x p (thenMap u a)

open Classical in
/-- The two pieces of a simplicial lifting problem define one map on
the union. In the overlap use the value of the specified restriction. -/
noncomputable def paste (b : Boundary (maps C K) n) (g : Partial P K n)
    {k} (z : (product C n).obj k) (h : (union P n).holds z) : K.obj k :=
  if hp : All P z.1 then g.run z.1 hp z.2
  else (show Grid C K k from b.atFace z.2 (h.resolve_left hp)).run z.1 (ident k)

variable (b : Boundary (maps C K) n) (g : Partial P K n)

theorem paste_sub {k} (x : Simplex C k) (a : Op k n) (p : All P x) :
    paste b g (x,a) (Or.inl p) = g.run x p a := by
  unfold paste
  exact dite_eq_left p

theorem paste_side (agree : Agrees b g) {k} (x : Simplex C k) (a : Op k n)
    (p : Proper a) :
    paste b g (x,a) (Or.inr p) = (show Grid C K k from b.atFace a p).run x (ident k) := by
  by_cases h : All P x
  · exact (paste_sub b g x a h).trans (agree a p x h (ident k)).symm
  · unfold paste
    exact dite_eq_right h

theorem paste_natural (agree : Agrees b g) {m k} (a : Op m k)
    (z : (product C n).obj k) (p : (union P n).holds z) :
    K.pull a (paste b g z p) = paste b g ((product C n).pull a z) ((union P n).stable a z p) := by
  obtain ⟨x,u⟩ := z
  cases p with
  | inl h =>
    exact (congrArg (K.pull a) (paste_sub b g x u h)).trans
      ((g.natural a x h u).trans (paste_sub b g _ _ (h.pre a)).symm)
  | inr h =>
    let f : Grid C K k := b.atFace u h
    have eq := congrArg (fun y : Grid C K m => y.run (thenMap a x) (ident m)) (b.natural u h a)
    exact (congrArg (K.pull a) (paste_side b g agree x u h)).trans
      ((f.natural a x (ident k)).trans (eq.trans (paste_side b g agree _ _ (h.pre a)).symm))

/-- For every target with the displayed simplicial homotopy lifting
property, the restriction of mapping spaces lifts against all boundaries. -/
theorem lift (kan : Fibrant K) (t : C.Obj) (top : ∀ x, C.le x t) (ht : P t)
    (agree : Agrees b g) : ∃ f : Grid C K n, Extends f g ∧ Fills b f := by
  obtain ⟨F,hf,ha⟩ := extend kan (contract t top ht) (paste b g) (paste_natural b g agree)
  let f : Grid C K n := ⟨fun x u => F (x,u),fun a x u => hf a (x,u)⟩
  refine ⟨f,?_,?_⟩
  · intro k x p u
    exact (ha (x,u) (Or.inl p)).trans (paste_sub b g x u p)
  · intro k a p
    apply grid_eq
    intro m x u
    have eq := congrArg (fun z : Grid C K m => z.run x (ident m)) (b.natural a p u)
    exact (ha (x,thenMap u a) (Or.inr (p.pre u))).trans
      ((paste_side b g agree x _ (p.pre u)).trans eq.symm)


variable {W : Type} {I : Order W}

/-- A tower whose attachment at each word extends a map on a subposet
containing a terminal vertex. The partial simplex is determined on every
compatible lower tuple and commutes with reindexing. -/
structure Attachments (I : Order W) where
  shape : W → Thin
  part : ∀ w, (shape w).Obj → Prop
  point : ∀ w, (shape w).Obj
  old : ∀ w, part w (point w)
  top : ∀ w x, (shape w).le x (point w)
  target : W → Space
  kan : ∀ w, Fibrant (target w)
  graph : ∀ w {n}, Previous I (fun v => Grid (shape v) (target v) n) w →
    Partial (part w) (target w) n → Prop
  single : ∀ w {n} (s : Previous I (fun v => Grid (shape v) (target v) n) w) d e,
    graph w s d → graph w s e → d = e
  definedOn : ∀ w {n} (s : Previous I (fun v => Grid (shape v) (target v) n) w),
    (∀ v (e : I.factor v w), ∃ p, graph v (below s e) p ∧ Extends (s v e) p) →
    ∃ p, graph w s p
  natural : ∀ w {k n} (a : Op k n) (s : Previous I (fun v => Grid (shape v) (target v) n) w)
    (p : Partial (part w) (target w) n), graph w s p →
    graph w (fun v h => (maps (shape v) (target v)).pull a (s v h))
      ⟨fun x q u => p.run x q (thenMap u a),fun b x q u => p.natural b x q (thenMap u a)⟩

namespace Attachments

variable (D : Attachments I)

def stages : Tower I where
  cell w := maps (D.shape w) (D.target w)
  allow w {_} s x := ∃ p, D.graph w s p ∧ Extends x p
  stable {w _ _} a {s x} h := by
    obtain ⟨p,hp,e⟩ := h
    exact ⟨_,D.natural w a s p hp,fun y q u => e y q (thenMap u a)⟩

theorem local_lift (w) : D.stages.LocalLift w := by
  intro n s b face
  obtain ⟨p,hp⟩ := D.definedOn w s.val s.good
  have agree : Agrees (C := D.shape w) (K := D.target w) b p := by
    intro m k a ha x q u
    obtain ⟨p',hp',e⟩ := face a ha
    have h := D.single w _ p' _ hp' (D.natural w a s.val p hp)
    subst p'
    exact e x q u
  obtain ⟨f,hf,h⟩ := lift b p (D.kan w) (D.point w) (D.top w) (D.old w) agree
  exact ⟨f,⟨p,hp,hf⟩,h⟩

theorem comparison :
    (∀ A : Family I, Acyclic (D.stages.solutions A)) ∧
    (∀ A B : Family I, ∀ incl : ∀ w, A.has w → B.has w, D.stages.RelativeLift incl) :=
  ⟨fun _ => D.stages.acyclic (fun w _ => D.local_lift w),
    fun _ _ i => D.stages.lift i (fun w _ _ => D.local_lift w)⟩

end Attachments

/-- A string of n+2 letters admits n+1 internal cuts. A subdivision
chooses the gaps at which to cut. Refinement adds cuts. -/
def subdivisions (n : Nat) : Thin where
  Obj := Fin (n+1) → Prop
  le p q := ∀ i, p i → q i
  refl _ _ := id
  trans p q i h := q i (p i h)

/-- The proper subdivisions exclude the single factor. -/
def punctured (n : Nat) (p : (subdivisions n).Obj) : Prop := ∃ i, p i

/-- The restriction from all subdivisions of a composite string to the
proper ones is a trivial fibration of mapping spaces. The terminal object
is the segmentation into single letters. -/
theorem string_lift (r : Nat) (kan : Fibrant K)
    (boundary : Boundary (maps (subdivisions r) K) n)
    (given : Partial (punctured r) K n) (agree : Agrees boundary given) :
    ∃ f : Grid (subdivisions r) K n, Extends f given ∧ Fills boundary f :=
  lift boundary given kan (fun _ => True) (fun _ _ _ => trivial) ⟨0,trivial⟩ agree

end WeakUnits.Relative.Terminal
