module
public import WeakUnits.PointwiseOnPure

@[expose] public section

/-! # A simultaneous span before imposing the source axioms -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
open FourNerve
variable {J : Category.{0,0}} {R : Target J (siteCat 4)}
    {D : J.Obj → Four.{0}} {F : StrictAction D}

theorem weak_cancel_left {A B C : Four.{0}} (u : Recursive A) (v : Recursive B) (w : Recursive C)
    {p : StrictMap A B} {q : StrictMap B C} (l : StrictMap.Unital q)
    (a : StrictMap.Weak p) (b : StrictMap.Weak (p.seq q)) : StrictMap.Weak q := by
  have t := a.unital v.coherent
  have h := (FourNerve.detects t u.comparisons v.comparisons u.coherent v.coherent).mpr a
  have k := (FourNerve.detects (StrictMap.unital_seq t l)
    u.comparisons w.comparisons u.coherent w.coherent).mpr b
  rw [action_seq t l] at k
  exact (FourNerve.detects l v.comparisons w.comparisons v.coherent w.coherent).mp
    (fun x => Pasting.HEquiv.cancel_left (h x) (k x))

namespace PresentedArrows

variable (P : PresentedArrows R) (i : Injective R) (B : Sides R)
    (c : ∀ j a, ComponentComparison ((B.labelled j).mark a))

def common (i : Injective R) : Common R := Common.of_injective i P.model P.present P.complete P.top

include P i c in
/-- Proposition 12.3 starting before either raw diagram is known to
belong to the source. Both legs cover every boundary, and both the
sides and the middle detect equivalences in the same target. -/
theorem strict_span :
    (∀ j, InSource (B.side j)) ∧
    ∃ s : MarkedSpan B, (∀ j a, Recursive.DK (s.covers j a).unital) ∧
      ∀ {a d} (f : J.Hom a d), StrictMap.Weak (s.action.res f) ↔ OnPure (R.res f) := by
  have h := fun j => P.source (B.labelled j) (c j)
  have k := fun j a => componentComparison_iff.mp (c j a)
  have b : B.Comparison :=
    ⟨⟨fun a j => (k j a).objects,fun j a => (k j a).arrows,fun j a => (k j a).middle⟩,
      fun j a => (k j a).top,fun j a => (k j a).separates⟩
  let s := MarkedSpan.construct (P.common i) b h
  refine ⟨h,s,s.dk h,?_⟩
  intro a d f
  have r (x) := (s.covers 0 x).weak ((h 0).recursive x).coherent
  rw [← P.detects (B.labelled 0) (c 0) f]
  have e := (s.span.leg 0).natural f
  constructor
  · intro w
    have v := StrictMap.weak_seq ((h 0).recursive a).coherent w (r a)
    rw [e] at v
    exact weak_cancel_left (s.middle.recursive d) ((h 0).recursive d) ((h 0).recursive a)
      ((h 0).unital f) (r d) v
  intro w
  have v := StrictMap.weak_seq ((h 0).recursive a).coherent (r d) w
  rw [← e] at v
  exact StrictMap.weak_cancel (r a) v

end PresentedArrows

end
end WeakUnits.Theta.Indexed
