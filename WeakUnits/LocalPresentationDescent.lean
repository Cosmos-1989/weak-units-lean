module
public import WeakUnits.LocalPresentationComplement

@[expose] public section

/-! # Descent on a chosen union of parts of the presentation diagram -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace LocalPair
variable {Q : SetPre C}

theorem same_label {i j : (index B).Obj} (u : (index B).Hom i j) (f : C.hom x i.src) :
    P.res f i.label = P.res (C.mul f u.val) j.label :=
  (congrArg (P.res f) u.property.symm).trans (P.comp _ _ _)

theorem along {i j : (index B).Obj} (u : (index B).Hom i j) (f : C.hom x i.src)
    (h : (cut D i.label).has f) : (cut D j.label).has (C.mul f u.val) :=
  (congrArg D.has (same_label u f)).mp h

structure System (B D : Part P) (Q : SetPre C) where
  leg : ∀ i : Fresh B, Label (cut D i.label) Q
  equal : ∀ {x} {i j : (index B).Obj} (u : (index B).Hom i j) (f : C.hom x i.src)
    (h : (cut D i.label).has f), (leg i).val f h = (leg j).val (C.mul f u.val) (along u f h)

namespace System
variable (a : System B D Q)

theorem agree {i j : (index B).Obj} (u : (index B).Hom i j) (f : C.hom x i.src) :
    HEq ((a.leg i).val f) ((a.leg j).val (C.mul f u.val)) := by
  have e : (cut D i.label).has f = (cut D j.label).has (C.mul f u.val) :=
    congrArg D.has (same_label u f)
  have r : ∀ {R S : Prop} (l : R → Q.obj x) (m : S → Q.obj x), R = S →
      (∀ i j, l i = m j) → HEq l m := by
    rintro _ _ l m rfl t
    exact heq_of_eq (funext fun i => t i i)
  exact r _ _ e fun i _ => a.equal u f i

def descAt (t : Cells B x) : D.has (label t) → Q.obj x :=
  Quot.hrecOn (motive := fun t => D.has (label t) → Q.obj x) t
    (fun p => (a.leg p.atShape).val p.leg)
    (by rintro _ _ ⟨u,p⟩; exact a.agree u p)

theorem desc_inject (i : Fresh B) (f : C.hom x i.src) (h : (cut D i.label).has f) :
    a.descAt (inject i f) h = (a.leg i).val f h := rfl

def desc : Label (over B D) Q where
  val := a.descAt
  natural := by
    intro x y u t
    exact Quot.inductionOn t fun p h => (a.leg p.atShape).natural u p.leg h

end System

end LocalPair

end WeakUnits.Theta.Attachment
