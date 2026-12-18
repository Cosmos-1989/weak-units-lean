module
public import WeakUnits.LowerComparison

@[expose] public section

/-! # Components of the top globe fibre are relative paths at a fixed pair of changes -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)

open Pasting.Arc (Rel Still atEnd)
open Outer (dom cod edgeBase)
variable {a : U.D.Frame}
abbrev anchor (X : Pre (theta 4)) := edgeBase (W := site 0) (X := T₃ X) (E₃ X)

theorem left_label (p : (U.Fibre a).obj m) :
    (dom (T₃ X)).app p.val = (X.obj disk₃).constant ((U.boundary a).side false) m := by
  have e := p.property false
  rw [face₄_false] at e
  exact e

theorem right_label (p : (U.Fibre a).obj m) :
    (cod (T₃ X)).app p.val = (X.obj disk₃).constant ((U.boundary a).side true) m := by
  have e := p.property true
  rw [face₄_true] at e
  exact e

theorem rel_of_cls {s t : (U.Fibre a).obj 0} (l : (U.Fibre a).cls s = (U.Fibre a).cls t) :
    Rel (anchor X) s.val t.val := by
  have q : Components.Path (U.Fibre a).edges s t := Quotient.exact l
  apply q.map Subtype.val
  rintro _ _ ⟨v,rfl,rfl⟩
  let b := atEnd (X := U.Fibre a) v 0
  refine ⟨v.val,rfl,rfl,(anchor X).app b.val,Theta.Positive.Boundary.Pair.ext ?_ ?_⟩
  · exact (U.left_label v).trans (congrArg (fun z => (X.obj disk₃).constant z 1)
      ((U.left_label b).trans ((X.obj disk₃).constant_zero _)).symm)
  exact (U.right_label v).trans (congrArg (fun z => (X.obj disk₃).constant z 1)
    ((U.right_label b).trans ((X.obj disk₃).constant_zero _)).symm)

theorem cls_of_rel {s t : (U.Fibre a).obj 0} (l : Rel (anchor X) s.val t.val) :
    (U.Fibre a).cls s = (U.Fibre a).cls t := by
  have k : Pasting.KanFibration (anchor X) :=
    (good U.fibrant (site 4)).next.next.next.endpoints _
  obtain ⟨v,e,f,w⟩ := l.compress k
  have j := Outer.still_ends (W := site 0) (X := T₃ X) (A := E₃ X) w 0
  have bound : ∀ b, (X.act ((topRim 3).face b)).app v =
      (X.obj disk₃).constant ((U.boundary a).side b) 1 := by
    intro b
    cases b
    · rw [face₄_false]
      exact j.1.trans (congrArg (fun z => (X.obj disk₃).constant z 1)
        ((congrArg (dom (T₃ X)).app e).trans ((U.left_label s).trans ((X.obj disk₃).constant_zero _))))
    rw [face₄_true]
    exact j.2.trans (congrArg (fun z => (X.obj disk₃).constant z 1)
      ((congrArg (cod (T₃ X)).app e).trans ((U.right_label s).trans ((X.obj disk₃).constant_zero _))))
  exact Quotient.sound (Components.Path.step (G := (U.Fibre a).edges)
    ⟨⟨v,bound⟩,Subtype.ext e,Subtype.ext f⟩)
end
end Representative
end WeakUnits.Rewriting.Construction
