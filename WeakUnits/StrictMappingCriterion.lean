module
public import WeakUnits.AutomaticUnitPreservation
public import WeakUnits.CanonicalCoverage
public import WeakUnits.RecognizedMaps
public import WeakUnits.ClosedComponents
public import WeakUnits.PresheafIntervals
public import WeakUnits.RecursiveRealizationTheorem

@[expose] public section

/-! # Testing a strict map before assuming preservation of weak units

Precompose the label of the target realization with the given strict map.
This gives a restriction to rectangular diagrams for every test presheaf.
The restriction always takes values in the unmarked homotopy end.
Whether it lands in the marked subspace and whether it is an equivalence
are separate tests.
-/
namespace WeakUnits.Cells.Native.Globular.Restriction
open Theta Theta.Site Theta.Positive
open Pasting (HEquiv)
open Outer (CompleteSegal)
open Tower.Tensor (functorial_iff morphism)
noncomputable section
variable {n : Nat} {A B : Model n}
    (m : Tower.Strict (FaceMap.ident (initial n)) A.val B.val)
    (Q : Display B) (T : Pre (theta n))

abbrev label := (m.onNerve.mor .unit).seq Q.label

/-- The source is the entire simplicial mapping space out of the chosen realization. -/
def rows := (Realization.pre (label m Q) T).thenMap
  (Ran.coherent (Rect.rho n) (A.val.nerve .unit) (restrict (site n) T))

abbrev marked (A : Model n) (T : Pre (theta n)) := Disks.rectDerived (A.val.marks .unit) T

def Factors (r : Pasting.Map (Q.obj.maps T) (marked A T).toSimp) : Prop :=
  r.thenMap (marked A T).incl = rows m Q T

theorem unique {r s : Pasting.Map (Q.obj.maps T) (marked A T).toSimp}
    (h : Factors m Q T r) (k : Factors m Q T s) : r = s :=
  Pasting.Map.ext fun t => Subtype.ext (congrArg (fun f => Pasting.Map.app f t)
    (Eq.trans h (Eq.symm k)))

private def family : Recognition.Family B.val (fun _ => Q.obj) :=
  fun a => by cases a; exact Q.label

private theorem recognized : Recognition.Recognized B.val (family Q) := by
  let f : ∀ a, Transform (B.val.real a) Q.obj := fun a => by cases a; exact Q.compare
  have d : ∀ a, (B.val.label a).seq (arrow (site n) (f a)) = family Q a :=
    fun a => by cases a; exact Q.agrees
  have w : ∀ a, Realization.Pointwise (f a) := fun a => by cases a; exact Q.weak
  exact Recognition.recognize (fun _ => Q.complete) (fun _ => Q.truncated_obj.2)
    ((Recognition.covers_equiv B.val.label (family Q) f d B.val.complete
      (fun _ => Q.complete) w).mp (Recognition.canonical B.property))

/-- Testing the single vertex given by the identity of the target realization suffices. -/
theorem identity_test :
    (marked A Q.obj).has ((rows m Q Q.obj).app (Transform.id Q.obj).plain) ↔ m.Marked := by
  change (marked A Q.obj).has ((Ran.coherent (Rect.rho n) (A.val.nerve .unit)
    (restrict (site n) Q.obj)).app (label m Q).plain) ↔ _
  refine (Disks.detected (A.val.marks .unit) Q.obj (label m Q).plain).trans ?_
  constructor
  · intro h
    obtain ⟨g,e⟩ := (Realization.adjoints _ Q.complete (label m Q)).mpr h
    let G : ∀ a, Transform (A.val.real a) Q.obj := fun a => by cases a; exact g
    exact Recognition.marked m G (q := A.val.label) (p := family Q)
      (fun a => by cases a; exact e)
      (Recognition.recognize A.val.complete (Recognition.truncated A.property)
        (Recognition.canonical A.property)) (recognized Q)
  intro h
  exact (((Labels.arrowAt h .unit).pre Q.obj).app ⟨_,Q.presents.choose⟩).property

variable {m} (h : m.Marked)

def positive := (Realization.test (B.val.marks .unit) Q.label Q.presents.choose T).thenMap
  ((Labels.arrowAt h .unit).pre T)

def pureSite := (positive Q T h).thenMap (PureSite.compare (A.val.marks .unit) T)

def restrictRows := (positive Q T h).thenMap (Disks.comparison (A.val.marks .unit) T)

theorem factor : Factors m Q T (restrictRows Q T h) := rfl

theorem through_pure :
    (pureSite Q T h).thenMap (PureSite.markedRows (A.val.marks .unit) T) = restrictRows Q T h :=
  congrArg (Pasting.Map.thenMap (positive Q T h)) (PureSite.factor _ _)

theorem sites (c : CompleteSegal T) :
    (HEquiv (positive Q T h) ↔ HEquiv (pureSite Q T h)) ∧
    (HEquiv (pureSite Q T h) ↔ HEquiv (restrictRows Q T h)) := by
  have a := PureSite.equivalence (A.val.marks .unit) T c.fibrant
  have b := PureSite.markedRows_equiv (A.val.marks .unit) T c.fibrant
  exact ⟨⟨fun w => w.comp a,HEquiv.cancel_right a⟩,by
    rw [← through_pure]
    exact ⟨fun w => w.comp b,HEquiv.cancel_right b⟩⟩

theorem detects :
    m.DK ↔ ∀ T, CompleteSegal T → HEquiv (restrictRows Q T h) := by
  have w : m.DK ↔ Realization.Pointwise (Realization.send (Labels.arrowAt h .unit)) :=
    (Tower.Strict.criterion A.property B.property h).symm.trans
      ⟨fun e => e .unit,fun e a => by cases a; exact e⟩
  rw [w,Realization.detects]
  refine forall_congr' fun T => ?_
  apply forall_congr'
  intro c
  have d := Q.presents.choose_spec T c
  have k := sites Q T h c
  exact Iff.trans (b := HEquiv (positive Q T h))
    ⟨fun e => d.comp e,HEquiv.cancel_left d⟩ (k.1.trans k.2)

variable (m)

/-- Preservation of weak units up to equivalence at all levels is exactly
the condition for the unmarked restriction to land in the marked subspace. -/
theorem preserves_iff : Tower.Tensor.Preserves m ↔
    ∀ T, CompleteSegal T → ∃ r, Factors m Q T r := by
  rw [morphism ((functorial_iff _).mpr A.property) ((functorial_iff _).mpr B.property)]
  constructor
  · exact fun e T _ => ⟨_,factor Q T e⟩
  intro w
  obtain ⟨r,e⟩ := w Q.obj Q.complete
  apply (identity_test m Q).mp
  rw [← show r.thenMap (marked A Q.obj).incl = _ from e]
  exact (r.app (Transform.id _).plain).property

/-- Proposition 7.4 for an arbitrary strict map. The target can be the
actual recursive completion, and the complete test objects are unrestricted. -/
theorem proposition_7_4 : m.DK ↔
    ∀ T, CompleteSegal T → ∃ r, Factors m Q T r ∧ HEquiv r := by
  constructor
  · intro w T c
    have a := Tower.Strict.marked_of_dk A.property B.property w
    exact ⟨_,factor Q T a,(detects Q a).mp w T c⟩
  intro w
  have b := (preserves_iff m Q).mpr (fun T c => (w T c).elim fun r e => ⟨r,e.1⟩)
  have e := (morphism ((functorial_iff _).mpr A.property)
    ((functorial_iff _).mpr B.property) m).mp b
  apply (detects Q e).mpr
  intro T c
  obtain ⟨r,k,l⟩ := w T c
  exact (unique m Q T k (factor Q T e)) ▸ l

variable (P : Display A)

/-- The comparison only uses the original map of positive nerves and the
two labels. In particular the component is taken before imposing markings. -/
def Agrees (g : Transform P.obj Q.obj) : Prop :=
  let S := (A.val.nerve .unit).maps (restrict (site n) Q.obj)
  S.cls (P.label.seq (arrow (site n) g)).plain = S.cls (label m Q).plain

theorem agrees_iff (F : Arrow A B) (g : Transform P.obj Q.obj) :
    Agrees F.read Q P g ↔ P.Represents Q F g := by
  rw [P.represents_iff]
  let R := (A.val.marks .unit).valid Q.obj
  have a := P.selected_formula Q g
  have b := Q.specified_formula F
  constructor
  · intro e
    apply Pasting.ComponentsOf.Closed.one (S := R) (fun v => (A.val.marks .unit).components v)
    exact (congrArg _ a).trans (Eq.trans e (congrArg _ b.symm))
  intro e
  exact (congrArg _ a.symm).trans
    ((congrArg R.incl.components e).trans (congrArg _ b))

variable {m Q P} {g : Transform P.obj Q.obj}

theorem Agrees.marked (e : Agrees m Q P g) : m.Marked := by
  apply (identity_test m Q).mp
  apply (Disks.detected (A.val.marks .unit) Q.obj (label m Q).plain).mpr
  have v := (P.selected Q g).property
  apply (A.val.marks .unit).components _ v
  rw [Pasting.Simp.quotient_zero,Pasting.Simp.quotient_zero]
  exact (congrArg _ (P.selected_formula Q g)).trans e

theorem Agrees.detects (e : Agrees m Q P g) : Realization.Pointwise g ↔ m.DK := by
  let F : Arrow A B := Arrow.pack e.marked
  have a : F.read = m := Arrow.read_pack e.marked
  rw [← a] at e ⊢
  exact P.detects Q ((agrees_iff Q P F g).mp e)

theorem Agrees.unique (e : Agrees m Q P g) {g' : Transform P.obj Q.obj}
    (d : Agrees m Q P g') : Theta.Direct.Interval g g' := by
  let F : Arrow A B := Arrow.pack e.marked
  have a : F.read = m := Arrow.read_pack e.marked
  rw [← a] at e d
  exact Theta.Direct.Interval.of_related Q.complete.fibrant.injective <|
    P.unique Q ((agrees_iff Q P F g).mp e) ((agrees_iff Q P F g').mp d)

variable (m Q P)

theorem realizes : Tower.Tensor.Preserves m ↔ ∃ g, Agrees m Q P g := by
  rw [morphism ((functorial_iff _).mpr A.property) ((functorial_iff _).mpr B.property)]
  constructor
  · intro h
    let F : Arrow A B := Arrow.pack h
    have a : F.read = m := Arrow.read_pack h
    rw [← a]
    exact ⟨_,(agrees_iff Q P F _).mpr (P.action_represents Q F)⟩
  exact fun ⟨_,e⟩ => e.marked

/-- The same strict map can be tested by two independently specified
successive completions or by all complete targets on rectangles. -/
theorem mapping_spaces :
    (∃ g, Agrees m Q P g ∧ Realization.Pointwise g) ↔
      ∀ T, CompleteSegal T → ∃ r, Factors m Q T r ∧ HEquiv r := by
  rw [← proposition_7_4]
  constructor
  · exact fun ⟨_,e,w⟩ => e.detects.mp w
  intro w
  obtain ⟨g,e⟩ := (realizes m Q P).mp (Tower.Strict.functorial_of_dk A.property B.property w)
  exact ⟨g,e,e.detects.mpr w⟩

end
end WeakUnits.Cells.Native.Globular.Restriction
