module
public import WeakUnits.DiagramCylinder

@[expose] public section

/-! # Functoriality of the positive mapping cylinder -/
namespace WeakUnits.Theta.Positive.Mor
open Site
open Pasting.MappingCylinder
variable {C : Cat} {W : Wide C} {P Q A B X Y : Space W}
    {f : Mor P Q} {g : Mor A B} {h : Mor X Y}
/-- Send a commutative square to its action on the mapping cylinders. -/
def tubeAlong (a : Mor P A) (b : Mor Q B) (e : a.seq g = f.seq b) :
    Mor f.tubeDiagram g.tubeDiagram where
  val x := push (a.val x) (b.val x) (fun {n} t =>
    congrArg (fun u : Mor P B => (u.val x).app (m := n) t) e)
  natural := by
    rintro x y n k l ⟨t | ⟨w,v⟩⟩
    · exact congrArg (cap (g.val x)) (b.natural k l t)
    exact congrArg (fun s => tube (g.val x) s v) (a.natural k l w)

theorem tube_project (a : Mor P A) (b : Mor Q B) (e : a.seq g = f.seq b) :
    (tubeAlong a b e).seq g.retract = f.retract.seq b := by
  apply Mor.ext
  rintro x n ⟨t | ⟨w,v⟩⟩
  · rfl
  exact congrArg (fun u : Mor P B => (u.val x).app (m := n) w) e

theorem tube_comp (a : Mor P A) (b : Mor Q B) (e : a.seq g = f.seq b)
    (u : Mor A X) (v : Mor B Y) (d : u.seq h = g.seq v)
    (w : (a.seq u).seq h = f.seq (b.seq v)) :
    tubeAlong (a.seq u) (b.seq v) w = (tubeAlong a b e).seq (tubeAlong u v d) := by
  apply Mor.ext
  rintro x n ⟨t | ⟨z,l⟩⟩ <;> rfl

end WeakUnits.Theta.Positive.Mor
