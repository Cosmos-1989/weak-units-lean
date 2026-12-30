module
public import WeakUnits.UnpuncturedPurePresentations

@[expose] public section

/-! # The unpunctured category is the category of all new sections at the step -/
namespace WeakUnits.Theta.Positive.PureSite.Term
open Site Strings Collapse Rect Attachment
open Ordinary Bar
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv SimpIso)
noncomputable section
variable {n : Nat} {P : SetPre (siteCat n)}
    {p : Cell P} {x y : (siteCat n).Obj}
namespace Step
variable (A : Step p)

def addLabel (i : FullPresentation p) : Fresh A.smaller where
  src := i.src
  label := ⟨i.label,real i.high,fun _ => .inr i.value⟩
  out v := A.fresh ((congrArg A.old i.value).mp (v.2 i.high))

def fullIndex : Ordinary.Fun (allPresentations p) (index A.smaller) where
  obj := A.addLabel
  map f := ⟨f.val,Subtype.ext f.property.2⟩
  one _ := rfl
  mul _ _ := rfl

theorem arrow_active {i j : (index A.smaller).Obj} (v : (index A.smaller).Hom i j) :
    (system n).active v.val := by
  apply Classical.byContradiction
  intro h
  exact i.out ((congrArg A.smaller.has v.property).mp ((old_iff j.out v.val).mpr h))

def fullRead : Ordinary.Fun (index A.smaller) (allPresentations p) where
  obj i := ⟨i.src,high i.out,i.label.val,new_total i.out _⟩
  map f := ⟨f.val,A.arrow_active f,congrArg Subtype.val f.property⟩
  one _ := rfl
  mul _ _ := rfl

theorem full_index_read : Bar.seq A.fullIndex A.fullRead = Bar.ident (allPresentations p) := rfl
theorem full_read_index : Bar.seq A.fullRead A.fullIndex = Bar.ident (index A.smaller) := rfl

theorem proper_piece (i : (index A.smaller).Obj) :
    Attachment.cut A.smaller i.label = (system n).proper i.src := overlap i.out

theorem at_apex : A.fullIndex.obj (apex p) = A.stage.globe := rfl

def forgetApex : Ordinary.Fun A.stage.punctured (index A.smaller) where
  obj i := ⟨i.src,i.label,A.outside i⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl

theorem include_compatibility :
    Bar.seq (includeProper p) A.fullIndex = Bar.seq A.encode A.forgetApex := rfl

theorem sends_root (i : Presentation p) :
    (A.fullIndex.map (root ((includeProper p).obj i))).val = A.stage.leg (A.encode.obj i) := rfl

end Step
end
end WeakUnits.Theta.Positive.PureSite.Term
