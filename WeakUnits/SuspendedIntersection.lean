module
public import WeakUnits.MeetingColumns

@[expose] public section

/-! # Suspension preserves the intersection of inputs at a globe -/

namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath Rect
open Pasting (Arrow)
noncomputable section

namespace Joining
variable {C : Cat} {W : Wide C} {o x y z : C.Obj}
    {l r : C.hom o x} {p q : C.hom x y} {X Y : Shape C}

theorem post_up (f : Hom X (susp x)) (a : C.hom x y)
    (i : Fin X.len) (j : Fin 1) (h : Cross f.outer i j) :
    (mul f (up a)).inner i j h = C.mul (f.inner i j h) a :=
  component f (up a) i j j h (self j) h

theorem meet_succ (m : Meets (C := C) l r p q) :
    Meets (C := wreath C) (up l) (up r) (up p) (up q) := by
  intro B f g e
  change Shape C at B
  change Hom B (susp x) at f g
  change mul f (up p) = mul g (up q) at e
  have v : f.outer = g.outer := by
    have he := congrArg Hom.outer e
    exact he
  have c (i : Fin B.len) (j : Fin 1) (t : Cross f.outer i j) : Cross g.outer i j :=
    v ▸ t
  have d (i : Fin B.len) (j : Fin 1) (t : Cross f.outer i j) :=
    m _ _ ((post_up f p i j t).symm.trans
      ((Support.Wreath.inner_eq e i j t (c i j t)).trans (post_up g q i j (c i j t))))
  let b : Hom B (susp o) := ⟨f.outer,fun i j t => Classical.choose (d i j t)⟩
  refine ⟨b,Hom.ext rfl ?_,Hom.ext v ?_⟩
  · intro i j _ k
    exact (post_up b l i j k).trans (Classical.choose_spec (d i j k)).1
  intro i j h _
  exact (post_up b r i j h).trans (Classical.choose_spec (d i j h)).2

end Joining
end
end WeakUnits.Theta.Positive
