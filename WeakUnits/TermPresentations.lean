module
public import WeakUnits.PureAttachment

@[expose] public section

/-! # Proper pure presentations with active refinements, independent of the chosen old part -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

open Ordinary
structure Presentation (p : Cell P) where
  src : (siteCat n).Obj
  high : ¬ low n src
  nonglobe : ¬ (system n).globe src
  label : P.obj src
  value : total high label = p

def presentations (p : Cell P) : Category.{0,0} where
  Obj := Presentation p
  Hom i j := { f : (siteCat n).hom i.src j.src //
    (system n).active f ∧ P.res f j.label = i.label }
  one _ := ⟨_,(system n).active_id _,P.ident _⟩
  mul f g := ⟨_,(system n).active_mul f.property.1 g.property.1,
    (P.comp f.val g.val _).symm.trans
      ((congrArg (P.res f.val) g.property.2).trans f.property.2)⟩
  left f := Subtype.ext ((siteCat n).left f.val)
  right f := Subtype.ext ((siteCat n).right f.val)
  assoc f g h := Subtype.ext ((siteCat n).assoc f.val g.val h.val)

theorem real (h : ¬ low n a) : a ≠ (siteCat n).pt := by
  rintro rfl
  exact h trivial

namespace Step
variable (A : Step p)

def lift (i : Presentation p) : A.larger.obj i.src :=
  ⟨i.label,real i.high,fun _ => .inr i.value⟩

theorem absent (i : Presentation p) : ¬ A.smaller.has (A.lift i) :=
  fun h => A.fresh ((congrArg A.old i.value).mp (h.2 i.high))

theorem present (i : Presentation p) : ¬ A.stage.domain.has (A.lift i) := by
  intro h
  obtain ⟨f,_⟩ := h.resolve_left (A.absent i)
  exact i.nonglobe ((system n).subglobe (globe_pre f) (peak_globe n))

def encode : Ordinary.Fun (Term.presentations p) A.stage.punctured where
  obj i := ⟨_,A.lift i,A.present i⟩
  map f := ⟨f.val,Subtype.ext f.property.2⟩
  one _ := rfl
  mul _ _ := rfl

def decode : Ordinary.Fun A.stage.punctured (Term.presentations p) where
  obj i := ⟨_,high (A.outside i),A.nonglobe i,i.label.val,new_total (A.outside i) _⟩
  map f := ⟨f.val,A.active f,congrArg Subtype.val f.property⟩
  one _ := rfl
  mul _ _ := rfl

theorem encode_decode : Bar.seq A.encode A.decode = Bar.ident (Term.presentations p) := rfl
theorem decode_encode : Bar.seq A.decode A.encode = Bar.ident A.stage.punctured := rfl

def contracts (h : Bar.Contracts (Term.presentations p)) : Bar.Contracts A.stage.punctured :=
  h.retract A.decode A.encode ⟨fun i => A.stage.punctured.one i,fun f =>
    (A.stage.punctured.right f).trans (A.stage.punctured.left f).symm⟩

def sendRoute {i j : (Term.presentations p).Obj}
    (r : Obstruction.Route (Term.presentations p).Hom i j) :
    Obstruction.Route A.stage.punctured.Hom (A.encode.obj i) (A.encode.obj j) := by
  induction r with
  | start => exact .start
  | next _ f ih => exact .next ih (A.encode.map f)
  | prev _ f ih => exact .prev ih (A.encode.map f)

theorem connected {i : (Term.presentations p).Obj}
    (h : Obstruction.Connected (Term.presentations p).Hom i) :
    Obstruction.Connected A.stage.punctured.Hom (A.encode.obj i) := by
  intro j
  obtain ⟨r⟩ := h (A.decode.obj j)
  exact ⟨A.sendRoute r⟩

end Step

end Term

end
end WeakUnits.Theta.Positive.PureSite
