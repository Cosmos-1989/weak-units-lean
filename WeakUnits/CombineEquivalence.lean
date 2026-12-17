module
public import WeakUnits.SeparateEdges

@[expose] public section

/-! # Fixed-vertex descent for the homotopy limit of interval spines -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

open Pasting (Over)
open Pasting.Over.Fields Boundary
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z)

open Bar (nerve)
variable {A} {N : Nat}

theorem combine_mono (A : Boundary P Z) (r : Points F S) :
    Function.Injective ((combine A F S).map.app (m := n)) := by
  intro s t e
  have w : s.key = t.key :=
    constant_mono A r (congrArg (forgetBars A F S).induce.map.app e)
  refine Record.ext w (fun j => Bar.Diagram.Base.Section.ext ?_ ?_)
  · exact (s.fits j).trans ((congrArg (A.adjacent S.len j).app w).trans (t.fits j).symm)
  exact congrArg (fun z : (barBase A F S).Section n => edgeCone z j) e

theorem combine_equiv (A : Boundary P Z) (r : Points F S)
    (h : ∀ t, Pasting.KanFibration (A.endpoint (F.obj t))) :
    Over.Equiv (combine A F S) :=
  Over.preimage_equiv (forget_kan A F S h) (deform A r) (lands A r)
    (combine A F S) (fun _ => combine_mono A r) combine_range

def familyMap (A : Boundary P Z) (F : Index V W) (S : Shape C) :
    Over.Hom (A.spans S) (assembled A F S) :=
  (Pasting.Over.Fields.map (A.adjacent S.len) (fun j => (A.suspended.eta F (S.slot j)).seq
    ((A.suspended.over F (S.slot j)).restrict (takeEdge F j)))).total (A.key S.len).proj

theorem family_equiv (A : Boundary P Z) (F : Index V W) (S : Shape C)
    (h : ∀ j, A.suspended.Dense F (S.slot j)) :
    Over.Equiv (familyMap A F S) :=
  (Pasting.Over.Fields.equiv (A.adjacent S.len)
    (f := fun j => (A.suspended.eta F (S.slot j)).seq
      ((A.suspended.over F (S.slot j)).restrict (takeEdge F j)))
    (fun j => Over.Equiv.comp (h j) (corner _))).total (A.key S.len).proj

end
end Rect
end Positive
end WeakUnits.Theta
