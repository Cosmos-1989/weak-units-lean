module
public import WeakUnits.LocalPresentationColimit

@[expose] public section

/-! # No identifications on the active complement beyond those determined by the label -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace LocalPair
variable {Q : SetPre C}

def name (s : P.obj x) (h : ¬ B.has s) : Cells B x :=
  inject ⟨x,s,h⟩ (C.unit x)

theorem label_name (s : P.obj x) (h : ¬ B.has s) : label (name s h) = s := P.ident s

theorem name_label (t : Cells B x) (h : ¬ B.has (label t)) :
    name (label t) h = t := by
  revert h
  refine Quot.inductionOn t ?_
  rintro ⟨i,p⟩ k
  let u : (index B).Hom ⟨x,P.res p i.label,k⟩ i := ⟨p,rfl⟩
  exact (relation u (C.unit x)).trans (congrArg (inject i) (C.left p))

theorem separates {t u : Cells B x} (h : ¬ B.has (label t))
    (e : label t = label u) : t = u := by
  have k : ¬ B.has (label u) := e ▸ h
  have f : ∀ (p q : P.obj x) (i : ¬ B.has p) (j : ¬ B.has q),
      p = q → name p i = name q j := by
    rintro p _ i j rfl
    rfl
  exact (name_label t h).symm.trans ((f _ _ h k e).trans (name_label u k))

theorem excision (B : Part P) : (comparison B).Excision where
  old _ h := h
  onto t h := ⟨name t h,label_name t h⟩
  one _ _ a _ e := separates a e

noncomputable def solutionIso (d : Problem B T U) :
    SimpIso d.solutions ((comparison B).pull d).solutions :=
  (excision B).iso d

end LocalPair

end WeakUnits.Theta.Attachment
