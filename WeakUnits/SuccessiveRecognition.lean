module
public import WeakUnits.DefinitionSeven
public import WeakUnits.GlobularRecognition
public import WeakUnits.PresheafIntervals
public import WeakUnits.RecognizedEquivalences
public import WeakUnits.RecursiveRealizationTheorem

@[expose] public section

/-! # Recognition on the successive unitalization and completion

The original rectangular label determines the comparison on each presentation.
The comparison on the recursive target uses its own label. No map from the
marked completion and no weak unit is required in the boundary test.
-/
namespace WeakUnits.Cells.Native.Recognition.Rectangular.Successive
open Theta Theta.Site Theta.Positive
open Outer (CompleteSegal)
open Rect.Multi (Top)
open Realization (Pointwise)
open Theta.Direct (Interval)
open Cells.Native.Globular (Model Display recursive)
noncomputable section

variable {n : Nat} {T : Globular n} {X Y : Pre (theta n)}
    {u : CoherentLabel T X}

/-- Restrict along the label of the specified presentation. -/
def Extends (P : Tower.Presentation T .unit) (u : CoherentLabel T X)
    (f : Transform P.obj X) : Prop :=
  (maps (T.nerve .unit) X).cls
    ((Ran.coherent (Rect.rho n) (T.nerve .unit) (restrict (site n) X)).app
      (P.label.seq (arrow (site n) f)).plain) = (maps (T.nerve .unit) X).cls u

variable {P : Tower.Presentation T .unit} {f g : Transform P.obj X}

theorem extends_iff : Extends P u f ↔ Compares u (P.compare.thenMap f) := by
  unfold Extends
  rw [← P.agrees]
  exact Iff.rfl

theorem unique (c : CompleteSegal X) (e : Extends P u f) (d : Extends P u g) :
    Interval f g :=
  Theta.Direct.Interval.of_related c.fibrant.injective
    ((Entire.into_equiv P.weak c.fibrant.injective).one
      (Induces.unique (fun _ => c) (extends_iff.mp e).family (extends_iff.mp d).family .unit))

theorem detects (c : CompleteSegal X) (t : Top X) (e : Extends P u f) :
    Covered (single u) ↔ Tower.Tensor.Functorial T ∧ Pointwise f := by
  rw [Tower.Tensor.functorial_iff,Induces.iff (fun _ => c) (fun _ => t)
    (extends_iff.mp e).family]
  exact and_congr Iff.rfl
    ⟨fun k a => Pasting.HEquiv.cancel_left (P.weak a) (k .unit a),
      fun k b => by cases b; exact fun a => (P.weak a).comp (k a)⟩

theorem extension (c : CompleteSegal X) (t : Top X) (z : Covered (single u))
    (P : Tower.Presentation T .unit) :
    ∃ f : Transform P.obj X, Extends P u f ∧ Pointwise f ∧
      (∀ g : Transform P.obj X, Extends P u g → Interval f g) ∧
      ∃ g : Transform X P.obj, Pointwise g ∧
        Interval (f.thenMap g) (Transform.id _) ∧ Interval (g.thenMap f) (Transform.id _) := by
  obtain ⟨_,j,r,w,_⟩ := lemma_8_1 T c t u z
  obtain ⟨f,v,h,_⟩ := P.along c j w
  have a : Extends P u f := extends_iff.mpr
    ((congrArg (Ran.coherent (Rect.rho n) (T.nerve .unit)
      (restrict (site n) X)).components (on_label (T.marks .unit) h)).trans r)
  obtain ⟨g,b,l,d⟩ := Rect.Direct.inverse P.complete.fibrant.injective
    c.fibrant.injective (p := f) v
  exact ⟨f,a,v,fun _ e => unique c a e,g,b,
    Theta.Direct.Interval.of_related P.complete.fibrant.injective l,
    Theta.Direct.Interval.of_related c.fibrant.injective d⟩

/-- The boundary tests characterize equivalence via the recursive stages.
In particular the forward direction constructs the recursive structure. -/
theorem lemma_8_1 (c : CompleteSegal X) (t : Top X) (u : CoherentLabel T X) :
    Covered (single u) ↔
    ∃ r : Tower.Tensor.Functorial T,
      let P := recursive (⟨T,(Tower.Tensor.functorial_iff T).mp r⟩ : Model n)
      ∃ f : Transform P.obj X, Extends P u f ∧ Pointwise f ∧
        (∀ g : Transform P.obj X, Extends P u g → Interval f g) ∧
        ∃ g : Transform X P.obj, Pointwise g ∧
          Interval (f.thenMap g) (Transform.id _) ∧ Interval (g.thenMap f) (Transform.id _) := by
  constructor
  · intro z
    exact ⟨(Tower.Tensor.functorial_iff T).mpr (Rectangular.lemma_8_1 T c t u z).1,
      extension c t z _⟩
  rintro ⟨r,f,e,w,_⟩
  exact (detects c t e).mpr ⟨r,w⟩

section Arrows
variable {A B : Model n} {P : Display A} {Q : Display B}
    {u : CoherentLabel A.val X} {v : CoherentLabel B.val Y}
    {f : Transform P.obj X} {b : Transform Q.obj Y}
    (e : Extends P u f) (d : Extends Q v b) (k : CompleteSegal Y)

include e d k

/-- Naturality for these extensions can be tested on the original coherent
rectangular labels. The homotopy is simultaneous at all shapes. -/
theorem square (F : Globular.Arrow A B) (g : Transform X Y) :
    Square F.read (fun _ => g) (single u) (single v) ↔
      Interval (f.thenMap g) ((P.action Q F).thenMap b) := by
  rw [natural_iff (m := F.read) (g := fun _ => g) (extends_iff.mp e).family (extends_iff.mp d).family
    (fun _ => k) F.marked,Theta.Direct.Interval.iff_related k.fibrant.injective]
  have a : Related (P.compare.thenMap (P.action Q F)) (F.send.thenMap Q.compare) :=
    P.action_represents Q F
  constructor
  · intro h
    apply (Entire.into_equiv P.weak k.fibrant.injective).one
    exact Eq.trans (h .unit) (a.post b).symm
  intro h x
  cases x
  exact (h.pre P.compare).trans (a.post b)

/-- A compatible strict map automatically preserves the units. Both square
tests and the DK test use the extension of the given label on each side. -/
theorem strict_square (c : CompleteSegal X) (s : Top X) (t : Top Y)
    (p : Covered (single u)) (q : Covered (single v))
    (m : Tower.Strict (FaceMap.ident (initial n)) A.val B.val) (g : Transform X Y) :
    Square m (fun _ => g) (single u) (single v) ↔
      ∃ F : Globular.Arrow A B, F.read = m ∧
        Interval (f.thenMap g) ((P.action Q F).thenMap b) ∧ (m.DK ↔ Pointwise g) := by
  constructor
  · intro h
    have w := Square.marked (fun _ => k) h (fun _ => c) (fun _ => s) (fun _ => t) p q
    let F : Globular.Arrow A B := Globular.Arrow.pack w
    have r : F.read = m := Globular.Arrow.read_pack w
    refine ⟨F,r,(square e d k F g).mp ?_,?_⟩
    · rw [r]
      exact h
    exact (Square.dk_iff (fun _ => k) (fun _ => c) (fun _ => s) (fun _ => t) p q h).trans
      ⟨fun j => j .unit,fun j _ => j⟩
  rintro ⟨F,r,h,_⟩
  rw [← r]
  exact (square e d k F g).mpr h

end Arrows
end
end WeakUnits.Cells.Native.Recognition.Rectangular.Successive
