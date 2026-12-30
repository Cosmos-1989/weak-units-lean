module
public import Geometry.DiagramLabels
public import WeakUnits.RealizationAdjunction
public import WeakUnits.MarkedHomotopy

@[expose] public section

/-! # Strict extension of marked labels and recognition of every representing map -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cylinders
open Disks (globes)
noncomputable section
namespace FullCylinder
variable {n : ℕ} {X Y : Full (theta n)} {P Q : Positive.Space (site n)}
    (A : Marking (globes n) P) (k : Complete X)
    (p : Mor P (restrict (site n) (read X))) (h : (A.valid (read X)).has p.plain)

def Extends (A : Marking (globes n) P) (p : Mor P (restrict (site n) (read X)))
    (f : completed A ⟶ X) : Prop :=
  (label A).seq (Positive.arrow (site n) (readMap f)) = p

include k in
theorem extension : (∃ f, Extends A p f) ↔ (A.valid (read X)).has p.plain := by
  constructor
  · rintro ⟨f,e⟩
    rw [← e]
    exact ((A.post (readMap f)).app ⟨_,labelled A⟩).property
  intro v
  obtain ⟨d⟩ := Pasting.TrivialFibration.contracts (lifting A _ ((complete_iff X).mp k))
  exact ⟨Sites.maps _ _ (Transform.forget (d.sectionMap.app ⟨_,v⟩)),
    congrArg Mor.forget (congrArg Subtype.val (d.right ⟨_,v⟩))⟩

include k in
theorem extension_test {f : completed A ⟶ X} (e : Extends A p f) :
    pointwise _ f ↔ Realization.Presents A p h := by
  rw [pointwise_fibrant _ (fixed A) k.1,
    ← Realization.pointwise_iff A ((complete_iff X).mp k) h
      (p := (readMap (iso A).inv).thenMap (readMap f)) e]
  exact ⟨fun t x => (point_iso (iso A).symm x).comp (t x),
    fun t x => Pasting.HEquiv.cancel_left (point_iso (iso A).symm x) (t x)⟩

include k in
theorem component_test {f : completed A ⟶ X}
    (e : (P.maps _).cls ((label A).seq (Positive.arrow (site n) (readMap f))).plain =
      (P.maps _).cls p.plain) :
    pointwise _ f ↔ Realization.Presents A p h := by
  have v : (A.valid (read X)).has
      ((label A).seq (Positive.arrow (site n) (readMap f))).plain := ((A.post (readMap f)).app ⟨_,labelled A⟩).property
  exact (extension_test A k _ v (f := f) rfl).trans
    (Realization.presents_path (h := v) (g := h) e)

theorem represents_iff :
    (∃ f, Extends A p f ∧ pointwise _ f) ↔ pointwise _ (link A k p h) := by
  rw [link_test]
  constructor
  · rintro ⟨f,e,w⟩
    exact (extension_test A k p h e).mp w
  intro t
  obtain ⟨f,e⟩ := (extension A k p).mpr h
  exact ⟨f,e,(extension_test A k p h e).mpr t⟩

end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
