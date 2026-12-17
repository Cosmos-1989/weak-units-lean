module
public import WeakUnits.RelativeTerminal
public import WeakUnits.Subdivision

@[expose] public section

/-!
# Lifting across a star

We use the two endpoint lifting properties of a simplicial test target
against products with monomorphisms. A finite zigzag of order homotopies
of a pair, from its identity to a map into the smaller part, then yields
relative extensions. The order homotopies need only exist on the star
where a new vertex is added. We keep the parameters fixed on an arbitrary
subobject throughout.
-/

namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve WeakUnits.Relative
open WeakUnits.Relative.Terminal
open WeakUnits.Subdivision (identity)

variable {C D : Thin} {P Q : C.Obj → Prop} {K X : Space} {V : Part X}

/-- Maps to K defined on NC|P × X and on NC × V. -/
def Domain (P : C.Obj → Prop) (V : Part X) {n} (s : Simplex C n) (x : X.obj n) : Prop :=
  All P s ∨ V.holds x

structure Label (P : C.Obj → Prop) (V : Part X) (K : Space) where
  val : ∀ {n} (s : Simplex C n) (x : X.obj n), Domain P V s x → K.obj n
  nat : ∀ {n m} (a : Op m n) (s : Simplex C n) (x : X.obj n) (h : Domain P V s x),
    K.pull a (val s x h) = val (thenMap a s) (X.pull a x)
      (h.imp (fun p => p.pre a) (V.stable a x))

def Contains (a : Label P V K) (b : Label Q V K) : Prop :=
  ∀ {n} (s : Simplex C n) (x : X.obj n) (p : Domain P V s x) (q : Domain Q V s x),
    a.val s x p = b.val s x q

/-- Lifting of the test object against both ends of the simplicial cylinder,
relative to every simplicial subobject. -/
def Kan (K : Space) : Prop :=
  ∀ (e : Bool) (Y : Space) (A : Part Y)
    (f : ∀ {k}, Y.obj k → K.obj k)
    (h : ∀ {k} (y : Y.obj k), A.holds y → Simplex interval k → K.obj k),
    (∀ {m k} (a : Op m k) (y : Y.obj k), K.pull a (f y) = f (Y.pull a y)) →
    (∀ {m k} (a : Op m k) (y : Y.obj k) (p : A.holds y) (t : Simplex interval k),
      K.pull a (h y p t) = h (Y.pull a y) (A.stable a y p) (thenMap a t)) →
    (∀ {k} (y : Y.obj k) (p : A.holds y), h y p (endpoint k e) = f y) →
    ∃ H : ∀ {k}, Y.obj k → Simplex interval k → K.obj k,
      (∀ {m k} (a : Op m k) (y : Y.obj k) (t : Simplex interval k),
        K.pull a (H y t) = H (Y.pull a y) (thenMap a t)) ∧
      (∀ {k} (y : Y.obj k) (p : A.holds y) (t : Simplex interval k), H y t = h y p t) ∧
      (∀ {k} (y : Y.obj k), H y (endpoint k e) = f y)

def Tensor (C : Thin) (X : Space) : Space where
  obj k := Simplex C k × X.obj k
  pull a z := (thenMap a z.1,X.pull a z.2)
  unit _ := Prod.ext rfl (X.unit _)
  comp a b _ := Prod.ext rfl (X.comp a b _)

def part (P : C.Obj → Prop) (V : Part X) : Part (Tensor C X) where
  holds z := Domain P V z.1 z.2
  stable a _ h := h.imp (fun p => p.pre a) (V.stable a _)

abbrev total (C : Thin) := fun _ : C.Obj => True

def Closed (P : C.Obj → Prop) (f : Map C C) : Prop := ∀ y, P y → P (f.app y)

def Runs (l : Label P V K) (f : Map C C) : Prop :=
  ∃ b : Label (total C) V K, ∀ {n} (s : Simplex C n) (x : X.obj n)
      (h : Domain P V (thenMap s f) x) (_ : Domain P V s x),
    b.val s x (.inl (fun _ => trivial)) = l.val (thenMap s f) x h

theorem Runs.step (kan : Kan K) (l : Label P V K) {f g : Map C C} (i : Below f g)
    (hf : Closed P f) (hg : Closed P g) : Runs l f ↔ Runs l g := by
  let r (t : Bool) := if t then g else f
  have move {n} (s : Simplex C n) (x : X.obj n) (d : Domain P V s x) (t : Simplex interval n) :
      Domain P V (interpolate i s t) x := by
    refine d.imp (fun p y => ?_) id
    change P (if (show Bool from t.app y) = true then g.app (s.app y) else f.app (s.app y))
    split
    · exact hg _ (p y)
    · exact hf _ (p y)
  have ends {n} (s : Simplex C n) (e : Bool) :
      interpolate i s (endpoint n e) = thenMap s (r e) := by
    cases e <;> exact map_eq fun _ => rfl
  have transfer (e j : Bool) (b : Runs l (r e)) : Runs l (r j) := by
    obtain ⟨b,hb⟩ := b
    let onAll {n} (z : (Tensor C X).obj n) := b.val z.1 z.2 (.inl (fun _ => trivial))
    let onPart {n} (z : (Tensor C X).obj n) (d : (part P V).holds z) (t : Simplex interval n) :=
      l.val _ _ (move z.1 z.2 d t)
    have start {n} (z : (Tensor C X).obj n) (d : (part P V).holds z) :
        onPart z d (endpoint n e) = onAll z := by
      have aux (s : Simplex C n) (ds : Domain P V s z.2) (hs : s = thenMap z.1 (r e)) :
          l.val s z.2 ds = onAll z := by subst s; exact (hb z.1 z.2 ds d).symm
      exact aux _ _ (ends _ _)
    obtain ⟨H,nh,hH,_⟩ := kan e (Tensor C X) (part P V) onAll onPart
      (fun a z => b.nat a _ _ _) (fun a z d t => l.nat a _ _ _) start
    refine ⟨⟨fun s x _ => H (s,x) (endpoint _ j),fun a s x _ => nh a (s,x) _⟩,?_⟩
    intro n s x h d
    have aux (u : Simplex C n) (hu : Domain P V u x) (eq : u = thenMap s (r j)) :
        l.val u x hu = l.val _ _ h := by subst u; rfl
    exact (hH (s,x) d (endpoint _ j)).trans (aux _ _ (ends _ _))
  exact ⟨transfer false true,transfer true false⟩

theorem Runs.land (l : Label P V K) (f : Map C C) (inP : ∀ y, P (f.app y)) : Runs l f :=
  ⟨⟨fun s x _ => l.val (thenMap s f) x (.inl (fun _ => inP _)),
    fun a _ _ _ => l.nat a _ _ _⟩,fun _ _ _ _ => rfl⟩

/-- A full subcategory on a collection of vertices. -/
def sub (C : Thin) (P : C.Obj → Prop) : Thin where
  Obj := {x : C.Obj // P x}
  le x y := C.le x.val y.val
  refl _ := C.refl _
  trans a b := C.trans a b

def incl (C : Thin) (P : C.Obj → Prop) : Map (sub C P) C :=
  ⟨fun x => x.val,fun e => e⟩

def factor {n} (s : Simplex C n) (h : All Q s) : Simplex (sub C Q) n :=
  ⟨fun i => ⟨s.app i,h i⟩,fun e => s.mono e⟩

def restrict (l : Label P V K) (Q : C.Obj → Prop) :
    Label (C := sub C Q) (fun x => P x.val) V K :=
  ⟨fun s x h => l.val (thenMap s (incl C Q)) x h, fun a _ _ _ => l.nat a _ _ _⟩

/-- A deformation of a full subcategory into its old part gives a lift
on its union with an already labelled subcategory. -/
theorem patch {A : C.Obj → Prop} (l : Label P V K)
    (cover : ∀ {n} (s : Simplex C n), All A s → All P s ∨ All Q s)
    (h : Runs (restrict l Q) (identity (sub C Q))) :
    ∃ b : Label A V K, Contains l b := by
  classical
  obtain ⟨w,hw⟩ := h
  have localEq {n} (s : Simplex C n) (x : X.obj n) (q : All Q s) (p : Domain P V s x) :
      w.val (factor s q) x (.inl fun _ => trivial) = l.val s x p :=
    hw (factor s q) x p p
  have extra {n} (s : Simplex C n) (x : X.obj n)
      (h : Domain A V s x) (e : ¬ Domain P V s x) : All Q s :=
    (cover s (h.resolve_right (fun v => e (.inr v)))).resolve_left (fun p => e (.inl p))
  let val {n} (s : Simplex C n) (x : X.obj n) (h : Domain A V s x) :=
    if p : Domain P V s x then l.val s x p
    else w.val (factor s (extra s x h p)) x (.inl fun _ => trivial)
  have old {n} (s : Simplex C n) (x : X.obj n) (h : Domain A V s x) (p : Domain P V s x) :
      val s x h = l.val s x p := dite_eq_left p
  have newVal {n} (s : Simplex C n) (x : X.obj n) (h : Domain A V s x) (q : All Q s) :
      val s x h = w.val (factor s q) x (.inl fun _ => trivial) := by
    by_cases p : Domain P V s x
    · exact (old s x h p).trans (localEq s x q p).symm
    · exact dite_eq_right p
  refine ⟨⟨val,?_⟩,fun s x p h => (old s x h p).symm⟩
  intro n m a s x h
  by_cases p : Domain P V s x
  · exact (congrArg (K.pull a) (old s x h p)).trans
      ((l.nat a _ _ _).trans (old _ _ (h.imp (fun t => t.pre a) (V.stable a _)) (p.imp (fun t => t.pre a) (V.stable a _))).symm)
  · have q := extra s x h p
    exact (congrArg (K.pull a) (newVal s x h q)).trans
      ((w.nat a _ _ _).trans (newVal _ _ (h.imp (fun t => t.pre a) (V.stable a _)) (q.pre a)).symm)

end WeakUnits.Join
