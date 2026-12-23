module
public import WeakUnits.PureSite
public import WeakUnits.PureSupport

@[expose] public section

/-! # The category of allowed arrows with a formal terminal object -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented

/-- The site API asks for a terminal object. There are no arrows from
the new terminal object to a shape. Set and space valued presheaves on
the original site will take the empty value there. -/
def Arr (W : Wide C) : Option C.Obj → Option C.Obj → Type
  | _, none => Unit
  | none, some _ => Empty
  | some x, some y => {f : C.hom x y // W.has f}

def unit (W : Wide C) : ∀ x, Arr W x x
  | none => ()
  | some x => ⟨_,W.unit x⟩

def mul (W : Wide C) : ∀ {x y z}, Arr W x y → Arr W y z → Arr W x z
  | _, _, none, _, _ => ()
  | _, none, some _, _, f => nomatch f
  | none, some _, some _, f, _ => nomatch f
  | some _, some _, some _, f, g => ⟨_,W.comp f.property g.property⟩

def cat (W : Wide C) : Cat where
  Obj := Option C.Obj
  hom := Arr W
  unit := unit W
  mul := mul W
  left := by
    rintro (_|a) (_|b) f
    · rfl
    · cases f
    · rfl
    exact Subtype.ext (C.left f.val)
  right := by
    rintro (_|a) (_|b) f
    · rfl
    · cases f
    · rfl
    exact Subtype.ext (C.right f.val)
  assoc := by
    intro a b c d f g h
    cases d with
    | none => rfl
    | some d =>
      cases c with
      | none => cases h
      | some c =>
        cases b with
        | none => cases g
        | some b =>
          cases a with
          | none => cases f
          | some a => exact Subtype.ext (C.assoc f.val g.val h.val)
  pt := none
  last _ := ()
  unique _ := rfl

abbrev put (W : Wide C) (x : C.Obj) : (cat W).Obj := some x
abbrev arr {x y : C.Obj} (f : C.hom x y) (h : W.has f) :
    (cat W).hom (put W x) (put W y) := ⟨f,h⟩


end Augmented
end
end WeakUnits.Theta.Positive
