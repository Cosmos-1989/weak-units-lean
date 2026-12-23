module
public import WeakUnits.RowFunctorial
public import WeakUnits.VerticalInclusion

@[expose] public section

/-! # Extension through an injective model after a change of indices -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
noncomputable section

theorem replace_mono (X : Pre C) : ∀ t n, Function.Injective (@((replace X).val t).app n) := by
  intro t n x y e
  have r (z : (X.obj t).obj n) :
      (Ran.atId (Entire.whole X) t).app (((replace X).val t).app z) = z :=
    (X.ident _).trans ((X.obj t).ident z)
  exact (r x).symm.trans ((congrArg (Ran.atId (Entire.whole X) t).app e).trans (r y))

theorem replace_vertical (X : Pre C) (t) : VerticalTest ((replace X).val t) :=
  (replace_equiv X t).vertical (replace_mono X t)

theorem extend_across (F : Fun D C) {B : Pre D} (h : InjectiveFibrant B)
    (p : Transform (X.pull F) B) (w : ∀ t, HEquiv (p.val t)) :
    ∃ g : Transform ((fibrantModel X).pull F) B, ((replace X).pull F).thenMap g = p ∧
      ∀ t, HEquiv (g.val t) := by
  obtain ⟨g,rfl⟩ := h ((replace X).pull F)
    (fun t => replace_mono X (F.obj t)) (fun t => replace_vertical X (F.obj t)) p
  exact ⟨g,rfl,fun t => HEquiv.cancel_left (replace_equiv X (F.obj t)) (w t)⟩

end
end Row

end Positive
end WeakUnits.Theta
