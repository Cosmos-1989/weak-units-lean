module
public import WeakUnits.DisplayedMorphisms

@[expose] public section

/-! # Recognition of the induced morphism by its positive labels alone -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise insert realize)
open Pasting (HEquiv Simp Map TrivialFibration simplex discrete)
open Rect.Multi (truncated)
noncomputable section
variable {n m k : Nat} {A B D : Model n}

namespace Display
variable (P : Display A) (Q : Display B) (R : Display D)

abbrev labels (A : Model n) (Q : Display B) :=
  ((A.val.marks .unit).valid Q.obj).toSimp

def selected (u : Transform P.obj Q.obj) : (labels A Q).obj 0 :=
  (Realization.project (A.val.marks .unit) Q.obj).app (P.compare.thenMap u).plain

def specified (Q : Display B) (f : Arrow A B) : (labels A Q).obj 0 :=
  (Realization.project (A.val.marks .unit) Q.obj).app (f.send.thenMap Q.compare).plain

theorem selected_formula (u : Transform P.obj Q.obj) :
    (P.selected Q u).val = (P.label.seq (arrow (site n) u)).plain :=
  congrArg (fun p => (Mor.seq p (arrow (site n) u)).plain) P.agrees

private theorem two_labels {U V : Positive.Space (site n)}
    {X Y Z : Pre (theta n)} {i : Mor U (restrict (site n) X)}
    {j : Mor V (restrict (site n) Y)} {d : Mor V (restrict (site n) Z)}
    {a : Mor U V} {u : Transform X Y} {v : Transform Y Z}
    (p : i.seq (arrow (site n) u) = a.seq j) (q : j.seq (arrow (site n) v) = d) :
    i.seq (arrow (site n) (u.thenMap v)) = a.seq d := by
  subst d
  exact congrArg (fun r => Mor.seq r (arrow (site n) v)) p

theorem specified_formula (f : Arrow A B) :
    (Q.specified f).val = ((f.read.onNerve.mor .unit).seq Q.label).plain :=
  congrArg Mor.plain (two_labels f.natural Q.agrees)

theorem represents_iff (f : Arrow A B) (u : Transform P.obj Q.obj) :
    P.Represents Q f u ↔
      (labels A Q).cls (P.selected Q u) = (labels A Q).cls (Q.specified f) := by
  let π := Realization.project (A.val.marks .unit) Q.obj
  have h : HEquiv π := HEquiv.of_trivial (Realization.lifting _ Q.complete)
  exact ⟨fun e => congrArg π.components e,fun e => h.one e⟩

end Display
end
end WeakUnits.Cells.Native.Globular
