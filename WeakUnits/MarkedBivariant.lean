module
public import WeakUnits.PureMarkedComparison

@[expose] public section

/-! # Simultaneous change of the marked source and the test presheaf -/
namespace WeakUnits.Theta.Positive.Marking.Hom
open Site
open Pasting (Simp Map)
noncomputable section
variable {C : Cat} {W : Wide C} {B : Collapses C} {P Q R : Space W}
  {A : Marking B P} {D : Marking B Q} {E : Marking B R}
  {T U V : Pre C} (h : Hom A D) (f : Transform T U)

def strictAction : Map (D.valid T).toSimp (A.valid U).toSimp :=
  (h.pre T).thenMap (A.post f)

def derivedAction : Map (D.coherent T).toSimp (A.coherent U).toSimp :=
  (h.before T).thenMap (A.after f)

theorem strict_id (A : Marking B P) (T : Pre C) :
    (unit A).strictAction (Transform.id T) = Pasting.identity _ := rfl

theorem derived_id (A : Marking B P) (T : Pre C) :
    (unit A).derivedAction (Transform.id T) = Pasting.identity _ :=
  Pasting.Map.ext fun _ => Subtype.ext (Ran.by_eval fun _ _ _ => rfl)

theorem strict_comp (l : Hom D E) (g : Transform U V) :
    (h.seq l).strictAction (f.thenMap g) = (l.strictAction f).thenMap (h.strictAction g) := rfl

theorem derived_comp (l : Hom D E) (g : Transform U V) :
    (h.seq l).derivedAction (f.thenMap g) = (l.derivedAction f).thenMap (h.derivedAction g) :=
  Pasting.Map.ext fun _ => Subtype.ext (Ran.by_eval fun _ _ _ => rfl)

theorem exchange : h.derivedAction f = (D.after f).thenMap (h.before U) :=
  Pasting.Map.ext fun _ => Subtype.ext (Ran.by_eval fun _ _ _ => rfl)

end
end WeakUnits.Theta.Positive.Marking.Hom
