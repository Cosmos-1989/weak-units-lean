module
public import WeakUnits.SliceUnit

@[expose] public section

/-! # The interval reduction for derived rectangular right extension, also with fixed boundaries -/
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

variable {a b c : Chart F S}

noncomputable abbrev Intervals (F : Index V W) (S : Shape C) :=
  Bar.fullCat (Slice.cat (next F) S) consecutive

noncomputable abbrev includeIntervals (F : Index V W) (S : Shape C) :=
  Bar.forget (Slice.cat (next F) S) consecutive

theorem restriction_equiv (F : Index V W) (S : Shape C)
    (P : Bar.Diagram (Slice.cat (next F) S)) :
    Pasting.HEquiv (P.restrict (includeIntervals F S)) :=
  (intervals F S).final P

variable {P : Space W.step} {Z : Simp} (A : Boundary P Z) (F : Index V W) (S : Shape C)

noncomputable def intervalBase := (A.over (next F) S).reindex (includeIntervals F S)

noncomputable def intervalUnit : Pasting.Over.Hom (A.level S) (intervalBase A F S).limit :=
  (A.eta (next F) S).seq ((A.over (next F) S).restrict (includeIntervals F S))

theorem dense_iff :
    A.Dense (next F) S ↔ Pasting.Over.Equiv (intervalUnit A F S) := by
  have e := (A.over (next F) S).final (intervals F S)
  exact ⟨fun h => Pasting.Over.Equiv.comp h e,fun h => Pasting.Over.Equiv.right e h⟩

end Rect
end Positive
end WeakUnits.Theta
