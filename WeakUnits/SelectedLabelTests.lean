module
public import WeakUnits.SelectedLabels
public import WeakUnits.GridStep

@[expose] public section

/-! # Coverage of the native nerve from selected points and equivalence on the last fibre -/
namespace WeakUnits.Cells.Native.Image
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Family
open Labels (point inner room)
open Realization (Pointwise)
open Outer (CompleteSegal)
open Outer.DK (sends onHomAt specified)
noncomputable section
variable {B : Type} {n d : Nat} {S : Signature B d} {A : Layer S}
    {h : d < 4} {a : B}

open Recognition (Covers covers_equiv hom_complete)
open Labels.Joint (individual)
open Recognition.PositiveFamily (exact_iff)

theorem final_test {U : Tower 4 S 0} {T : B → Pre (theta 0)}
    (q : Recognition.Family U T) (k : ∀ a, (q a).Weak) :
    Covers U q := by
  cases U with
  | last A =>
    apply (exact_iff q).mp
    refine ⟨fun a v => (k a (theta 0).pt).onto v,?_⟩
    intro a x y e
    have g := (k a (theta 0).pt).one (x := x) (y := y) e
    exact (Pasting.identity (Pasting.discrete (A.X a))).connected (Quotient.exact g)

theorem last_label {F : Cells.Family S 0} {G : Grids F} {U : Tower 4 S 0}
    (u : Image U.system G) {T : B → Pre (theta 0)}
    (q : ∀ a, Mor (G.diagrams a) (restrict (site 0) (T a))) (k : ∀ a, (q a).Weak) :
    Covers U (labelling u q) :=
  final_test _ (fun a x => (u.weak a x).comp (k a x))

variable {F : Cells.Family S (n+1)}
    {U : Tower 4 A.next n} {M : Mark F A} {G : Grids M.inside}
    (u : Image U.system G)
    {T : B → Pre (theta (n+1))} {Y : A.Ends → Pre (theta n)}
    {p : ∀ a, Mor ((M.select G h).diagrams a) (restrict (site (n+1)) (T a))}
    {q : ∀ b, Mor (G.diagrams b) (restrict (site n) (Y b))}

theorem step_label (b : M.Fibres G h p q)
    (k : ∀ a, CompleteSegal (T a)) (l : ∀ e, CompleteSegal (Y e))
    (o : M.HasPoints G h p) (z : Covers U (labelling u q)) :
    Covers (Tower.step h A U) (labelling (U := Tower.step h A U) (u.step h) p) := by
  let r := labelling (U := Tower.step h A U) (u.step h) p
  refine ⟨?_,?_⟩
  · intro a v
    obtain ⟨x,e⟩ := o a v
    exact ⟨x,congrArg _ ((u.point_eq p x).symm.trans e)⟩
  exact (covers_equiv (U := U) (labelling u q) (individual r)
    (fun e => (reading b e).thenMap (u.adjust p e)) (u.hom_label b)
    l (hom_complete r k) (fun e t => (reading_equiv b e t).comp (u.adjust_equiv p e t))).mp z

end
end WeakUnits.Cells.Native.Image
