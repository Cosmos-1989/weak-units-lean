module
public import WeakUnits.FiniteMapping
public import WeakUnits.RecursiveUnitPath

@[expose] public section

/-! # Comparison with the result of outer unitalization and completion at each boundary -/
namespace WeakUnits.Cells.Native.Tower
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise insert realize)
noncomputable section
variable {B : Type} {n d w : Nat} {S : Signature B d w}
    {A : Layer S} {h : d < w} {U : Tower w A.next n}

/-- An independent complete target with a marked universal label. -/
structure Presentation (V : Tower w S n) (a : B) where
  obj : Pre (theta n)
  complete : CompleteSegal obj
  label : Mor (V.nerve a) (restrict (site n) obj)
  presents : Assembly.succeeds (V.marks a) label

def Recursive.present : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    {V : Tower w S n} → V.Recursive → (a : B) → Presentation V a
  | _,_,_,_,.last L,_,a =>
    ⟨(last L).real a,(last L).complete a,(last L).label a,
      Realization.marked _,Realization.presents _⟩
  | _,_,_,_,.step _ _ _,r,a =>
    ⟨r.test.target a,r.test.complete a,r.test.label a,
      Assembly.once _ _ r.test.stable_labels a⟩

theorem Recursive.step_target (r : Recursive (step h A U)) (a : B) :
    (r.present a).obj = r.test.target a := rfl

theorem Recursive.step_label (r : Recursive (step h A U)) (a : B) :
    (r.present a).label = r.test.label a := rfl

namespace Presentation
variable {V : Tower w S n} {a : B} (P : Presentation V a)

theorem extension :
    ∃ t : Transform (V.real a) P.obj,
      (V.label a).seq (arrow (site n) t) = P.label ∧ Pointwise t := by
  obtain ⟨k,h⟩ := P.presents
  obtain ⟨t,e⟩ := (Realization.adjoints _ P.complete P.label).mpr k
  exact ⟨t,e,(Realization.pointwise_iff _ P.complete k e).mpr h⟩

def compare : Transform (V.real a) P.obj := P.extension.choose

theorem agrees : (V.label a).seq (arrow (site n) P.compare) = P.label :=
  P.extension.choose_spec.1

theorem weak : Pointwise P.compare := P.extension.choose_spec.2

end Presentation

end
end WeakUnits.Cells.Native.Tower
