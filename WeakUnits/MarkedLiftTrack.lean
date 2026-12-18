module
public import WeakUnits.MarkedLift
public import WeakUnits.EdgeBorder

@[expose] public section

/-! # Relative uniqueness and comparison paths for strict adjoints -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Marking
open Pasting.Arc (atEnd constant lift_ends)
variable {B : Collapses C} {A : Marking B P} {D : Marking B Q} {F : Forms W}
    {p q : Transform (A.realization F) T}

/-- The track fixes the *entire* positive label. -/
def Track (A : Marking B P) (F : Forms W) (p q : Transform (A.realization F) T) :=
  ∃ u : ((A.realization F).maps T).obj 1, atEnd u 0 = p.plain ∧ atEnd u 1 = q.plain ∧
    (A.select F T).app u = (A.valid T).toSimp.constant ((A.select F T).app p.plain) 1

theorem unique (k : Marks.Tests B T)
    (e : (A.label F).seq (arrow W p) = (A.label F).seq (arrow W q)) :
    Track A F p q := by
  let a (i : Fin 2) := if i = 0 then p.plain else q.plain
  let z := (A.select F T).app p.plain
  have h : ∀ i, (A.select F T).app (a i) = atEnd ((A.valid T).toSimp.constant z 1) i := by
    intro i
    rw [constant]
    unfold a
    split
    · rfl
    exact Subtype.ext (congrArg Mor.plain e.symm)
  obtain ⟨u,t,g⟩ := lift_ends (A.lifting F k) a _ h
  exact ⟨u,t 0,t 1,g⟩

theorem compare_square {r : Transform (D.realization F) Y} (k : Marks.Tests B T)
    (h : Hom A D) (g : Transform Y T)
    (e : (A.label F).seq (arrow W p) =
      h.map.seq ((D.label F).seq (arrow W (r.thenMap g)))) :
    Track A F p ((h.push F).thenMap (r.thenMap g)) := by
  apply unique k
  exact e.trans (congrArg (fun a => a.seq (arrow W (r.thenMap g))) (h.natural F).symm)

end Marking

end Positive
end WeakUnits.Theta
