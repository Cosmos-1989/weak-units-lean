module
public import WeakUnits.RestrictComparisons
public import WeakUnits.ChosenContraction

@[expose] public section

/-! # A coherent comparison over the prescribed labels on an arbitrary small diagram -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
open WeakUnits.Cells WeakUnits.Cells.Native
open Outer (CompleteSegal)
open Realization (Pointwise Presents insert)
open Realization.Lambda (link)
namespace UniversalRealization
variable (R : UniversalRealization)
open Pasting (Simp Map)
open Pasting.Fillers (Acyclic)
open Ordinary.Factoring
variable {J : Ordinary.Category.{0,0}} (P : Ordinary.Fun J source.toCategory)

private theorem pull {n : Nat} {V W : Positive.Space (site n)}
    {K L M : Pre (theta n)} {a : Mor V W} {i : Mor V (restrict (site n) K)}
    {j : Mor W (restrict (site n) L)} {k : Mor W (restrict (site n) M)}
    {u : Transform K L} {v : Transform L M}
    (p : i.seq (Positive.arrow (site n) u) = a.seq j)
    (q : j.seq (Positive.arrow (site n) v) = k) :
    i.seq (Positive.arrow (site n) (u.thenMap v)) = a.seq k := by
  subst k
  exact congrArg (fun r : Mor V (restrict (site n) L) =>
    r.seq (Positive.arrow (site n) v)) p

theorem pre_over {A B : source.Obj} (f : source.Hom A B)
    {p : Transform (FourNerve.real B.val) (R.obj B)}
    (h : (insert (FourNerve.marks B.val)).seq (arrow (site 4) p) = R.name B) :
    R.over f ((FourNerve.action f.property).thenMap p) :=
  pull (Realization.natural (FourNerve.marked f.property)) h

theorem square_fixed (t : (R.coherent P).obj 0) {a b : J.Obj} (f : J.Hom a b) :
    Realization.Fixed (FourNerve.marks (P.obj a).val)
      ((R.atObject P t a).thenMap (R.map (P.map f)))
      ((FourNerve.action (P.map f).property).thenMap (R.atObject P t b)) := by
  refine R.relative (P.map f) (R.post_over (P.map f) (R.at_name P t a)) ?_
  exact R.pre_over (P.map f) (R.at_name P t b)

/-- An actual coherent comparison and its compatibility with every
arrow. Higher choices in the end have fillers relative to any simplicial
subset of any parameter space. -/
theorem coherent_comparison :
    Acyclic (R.coherent P) ∧ Nonempty ((R.coherent P).obj 0) ∧
    ∀ t : (R.coherent P).obj 0,
      (∀ x, Pointwise (R.read P t x) ↔ source.weak (P.map x.val)) ∧
      (∀ a, Pointwise (R.atObject P t a) ∧
        (insert (FourNerve.marks (P.obj a).val)).seq (arrow (site 4) (R.atObject P t a)) =
          R.name (P.obj a)) ∧
      ∀ {a b : J.Obj} (f : J.Hom a b), Realization.Fixed (FourNerve.marks (P.obj a).val)
        ((R.atObject P t a).thenMap (R.map (P.map f)))
        ((FourNerve.action (P.map f).property).thenMap (R.atObject P t b)) :=
  ⟨R.coherent_acyclic P,Pasting.Fillers.Acyclic.point (R.coherent_acyclic P),
    fun t => ⟨R.read_iff P t,fun a => ⟨R.equivalent P t a,R.at_name P t a⟩,
      fun f => R.square_fixed P t f⟩⟩

end UniversalRealization
end
end WeakUnits.Theta.Direct
