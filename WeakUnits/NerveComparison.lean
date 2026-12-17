module
public import WeakUnits.Rezk
public import WeakUnits.Localization

@[expose] public section

/-!
# Levelwise comparison of relative nerves

The component calculation is on the bisimplicial set itself. The positive
degree comparison below takes a system of groups with transport and
free representatives on preorders as input. Its assumptions specify the
interface needed from a construction of homotopy groups. Realization and
the simplicial approximation theorem are not proved by this calculation.
-/
namespace WeakUnits.Rezk
open WeakUnits.Ordinary WeakUnits.CutMaps WeakUnits.Tamsamani
universe u v w z r s
variable {C : Ordinary.Relative.{u,v}} {D : Ordinary.Relative.{w,z}} {k : Nat}

abbrev Vertex (C : Ordinary.Relative) (k : Nat) := Grid C (Nerve.ordinal 0) (Nerve.ordinal k)
abbrev level (k : Nat) : Shape 1 := (k,())

def time : Map (Nerve.ordinal 1) Nerve.interval where
  app i := decide ((i : Fin 2).val = 1)
  mono := by
    intro i j e
    change (i : Fin 2).val ≤ (j : Fin 2).val at e
    change decide ((i : Fin 2).val = 1) = true → decide ((j : Fin 2).val = 1) = true
    simp only [decide_eq_true_eq]
    have hi : (i : Fin 2).val < 2 := Fin.isLt i
    have hj : (j : Fin 2).val < 2 := Fin.isLt j
    omega

theorem step_edge (laws : WeakLaws C) {x y : Vertex C k} (t : Transformation x.val y.val) :
    (edges (nerve C) (level k)).edge x y := by
  let a := constant (Nerve.ordinal 1) (Y := Nerve.ordinal 0) (0 : Fin 1)
  let z := prism (A := x) (B := y) laws t a time
  have e : constant (Nerve.ordinal 0) (Y := Nerve.ordinal 0) (0 : Fin 1) =
      same (Nerve.ordinal 0) := map_eq fun i => Subsingleton.elim (α := Fin 1) _ _
  refine ⟨z,?_,?_⟩
  · have h := (prism_ends (A := x) (B := y) laws t
      (constant (Nerve.ordinal 0) (Y := Nerve.ordinal 0) (0 : Fin 1))).1
    exact h.trans (congrArg (fun b => pull b (same (Nerve.ordinal k)) x) e)
  · have h := (prism_ends (A := x) (B := y) laws t
      (constant (Nerve.ordinal 0) (Y := Nerve.ordinal 0) (0 : Fin 1))).2
    exact h.trans (congrArg (fun b => pull b (same (Nerve.ordinal k)) y) e)

theorem Path.components (laws : WeakLaws C) {x y : Vertex C k} (h : Path x y) :
    cls (nerve C) (p := level k) x = cls (nerve C) (p := level k) y := by
  induction h with
  | step e => exact Quotient.sound (Components.Path.step (step_edge laws e))
  | refl => rfl
  | rev _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh

/-- The map of actual vertical component sets at each string length is
bijective. This does not require approximating any sphere. -/
theorem components_bijective (F : RelFun C D) (Q : RelFun D C)
    (lc : WeakLaws C) (ld : WeakLaws D)
    (left : Spans F Q (Nerve.ordinal 0) (Nerve.ordinal k))
    (right : NaturalChain (.identity D) (Q.follow F)) :
    Function.Injective (pcMap (nerveMap F) (level k)) ∧
    Function.Surjective (pcMap (nerveMap F) (level k)) := by
  have l : Function.LeftInverse (pcMap (nerveMap Q) (level k)) (pcMap (nerveMap F) (level k)) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact (Path.components (k := k) lc (left_paths F Q lc left x)).symm
  have r : Function.RightInverse (pcMap (nerveMap Q) (level k)) (pcMap (nerveMap F) (level k)) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact (Path.components (k := k) ld (right.tests x)).symm
  exact ⟨l.injective,r.surjective⟩


open WeakUnits.Localization

/-- Each test shape has a chosen vertex. Its dimension index n is the
group degree minus one. The geometric application uses subdivisions of
triangulated spheres. -/
structure Shapes where
  index : Nat → Type
  poset : ∀ n, index n → Thin
  mark : ∀ n i, (poset n i).Obj

def basepoint {J : Thin} (x : J.Obj) (A : Grid C J (Nerve.ordinal k)) : Vertex C k :=
  pull (constant (Nerve.ordinal 0) x) (same (Nerve.ordinal k)) A

variable {X : System.{_,r} (Vertex C k)} {Y : System.{_,s} (Vertex D k)}
    {J : Shapes}

/-- Transport-compatible evaluations of the test diagrams. Only a
single natural transformation must be interpreted at a time. -/
structure Samples (J : Shapes) (X : System (Vertex C k)) where
  value : ∀ n (i : J.index n) (A : Grid C (J.poset n i) (Nerve.ordinal k)),
    (X.pi (basepoint (J.mark n i) A) n).carrier
  step : ∀ n i (A B : Grid C (J.poset n i) (Nerve.ordinal k)), Transformation A.val B.val →
    X.Free n (value n i A) (value n i B)

/-- Sufficiently many free representatives, only required on the source. -/
def Dense (U : Samples J X) : Prop :=
  ∀ x n (a : (X.pi x n).carrier), ∃ i A, X.Free n a (U.value n i A)

def Samples.tests (U : Samples J X) (d : Dense U) : Tests X where
  index n := Σ i, Grid C (J.poset n i) (Nerve.ordinal k)
  base n i := basepoint (J.mark n i.1) i.2
  sample n i := U.value n i.1 i.2
  dense := by
    intro x n a
    obtain ⟨i,A,h⟩ := d x n a
    exact ⟨⟨i,A⟩,h⟩

/-- Applying a relative functor commutes up to free homotopy with
evaluation of each test. This does not require injectivity on tests. -/
def Compatible (F : RelFun C D) (U : Samples J X) (V : Samples J Y)
    (f : Localization.Map X Y) : Prop :=
  ∀ n i A, Y.Free n (f.push _ n (U.value n i A)) (V.value n i (send F A))

/-- Derivation of the free comparison in arbitrary positive degrees
from spans of actual diagrams. -/
theorem test_spans (F : RelFun C D) (Q : RelFun D C) (lc : WeakLaws C)
    (spans : ∀ n i, Spans F Q (J.poset n i) (Nerve.ordinal k))
    (U : Samples J X) (V : Samples J Y) (d : Dense U)
    (f : Localization.Map X Y) (q : Localization.Map Y X)
    (hf : Compatible F U V f) (hq : Compatible Q V U q) :
    TestSpans f q (U.tests d) := by
  rintro n ⟨i,A⟩
  obtain ⟨B,⟨l⟩,⟨r⟩⟩ := spans n i A
  let M : Grid C (J.poset n i) (Nerve.ordinal k) := ⟨B,transfer lc l A.property⟩
  refine ⟨_,U.value n i M,U.step n i M A l,?_⟩
  have e := (q.preserves_free (hf n i A)).trans (hq n i (send F A))
  exact (U.step n i M (send Q (send F A)) r).trans e.symm

/-- One path per vertex transports all classes across one arrow of
a natural zigzag. -/
def Moves (f g : Localization.Map Y Y) : Prop :=
  ∀ y, ∃ p : Y.path (f.obj y) (g.obj y), ∀ n x, Y.act p n (f.push y n x) = g.push y n x

theorem NaturalChain.moves (E : RelFun D D → Localization.Map Y Y)
    (step : ∀ F G, Leg (restrict F (fun _ => True)) (restrict G (fun _ => True)) →
      Moves (E F) (E G)) {F G} (h : NaturalChain F G) : Moves (E F) (E G) := by
  induction h with
  | step e => exact step _ _ e
  | refl _ => exact fun y => ⟨Y.refl _,fun _ x => Y.act_refl _ _ _⟩
  | rev _ ih =>
    intro y
    obtain ⟨p,hp⟩ := ih y
    exact ⟨Y.rev p,fun n x => by rw [← hp, Y.act_back]⟩
  | join _ _ ih jh =>
    intro y
    obtain ⟨p,hp⟩ := ih y
    obtain ⟨q,hq⟩ := jh y
    exact ⟨Y.join p q,fun n x => by rw [Y.act_join,hp,hq]⟩

def identMap (Y : System (Vertex D k)) : Localization.Map Y Y where
  obj := id
  onPath p := p
  push _ _ x := x
  push_one _ _ := rfl
  push_mul _ _ _ _ := rfl
  natural _ _ _ := rfl

def roundTrip (q : Localization.Map Y X) (f : Localization.Map X Y) : Localization.Map Y Y where
  obj y := f.obj (q.obj y)
  onPath p := f.onPath (q.onPath p)
  push y n x := f.push _ n (q.push y n x)
  push_one _ _ := by rw [q.push_one,f.push_one]
  push_mul _ _ _ _ := by rw [q.push_mul,f.push_mul]
  natural p n x := by rw [q.natural,f.natural]

theorem groups_detected (F : RelFun C D) (Q : RelFun D C) (lc : WeakLaws C)
    (spans : ∀ n i, Spans F Q (J.poset n i) (Nerve.ordinal k))
    (U : Samples J X) (V : Samples J Y) (d : Dense U)
    (f : Localization.Map X Y) (q : Localization.Map Y X)
    (hf : Compatible F U V f) (hq : Compatible Q V U q)
    (E : RelFun D D → Localization.Map Y Y)
    (unit : E (.identity D) = identMap Y) (comp : E (Q.follow F) = roundTrip q f)
    (step : ∀ H G, Leg (restrict H (fun _ => True)) (restrict G (fun _ => True)) →
      Moves (E H) (E G))
    (h : NaturalChain (.identity D) (Q.follow F)) : Detected f := by
  have right := h.moves E step
  rw [unit,comp] at right
  exact comparison_of_spans f q (U.tests d) (test_spans F Q lc spans U V d f q hf hq) right

end WeakUnits.Rezk
