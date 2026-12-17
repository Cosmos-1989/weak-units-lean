module
public import WeakUnits.PositiveMarking

@[expose] public section

/-! # The marked left Kan extension and the mapping property before fibrant replacement -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
variable {W : Wide C} {P Q R : Space W} {B : Collapses C}

namespace Marking
variable (A : Marking B P) (F : Forms W)

noncomputable def compare (T : Pre C) :
    Pasting.SimpIso ((A.image F).valid T).toSimp (A.valid T).toSimp where
  to :=
    { app := fun t => ⟨_,(A.image_iff F t.val).mp t.property⟩
      natural := fun u t => Subtype.ext ((F.enriched P T).to.natural u t.val) }
  inv :=
    { app := fun t => ⟨(F.enriched P T).inv.app t.val,
        (A.image_iff F _).mpr (by rw [(F.enriched P T).right]; exact t.property)⟩
      natural := fun u t => Subtype.ext ((F.enriched P T).inv.natural u t.val) }
  left t := Subtype.ext ((F.enriched P T).left t.val)
  right t := Subtype.ext ((F.enriched P T).right t.val)

noncomputable def realization : Pre C := (A.image F).attach

noncomputable def label : Mor P (restrict W (A.realization F)) :=
  (F.eta P).seq (arrow W (A.image F).inclusion)

noncomputable def select (T : Pre C) :
    Map ((A.realization F).maps T) (A.valid T).toSimp :=
  ((A.image F).into T).thenMap (A.compare F T).to

theorem select_label (T : Pre C) : (A.select F T).thenMap (A.valid T).incl =
    (restriction W (A.realization F) T).thenMap ((A.label F).into _) := rfl

theorem lifting (t : Marks.Tests B T) : Pasting.TrivialFibration (A.select F T) :=
  Pasting.TrivialFibration.seq ((A.image F).test t) (A.compare F T).trivial

theorem contraction (t : Marks.Tests B T) : Nonempty (Pasting.Contraction (A.select F T)) :=
  Pasting.TrivialFibration.contracts (A.lifting F t)

theorem essential (t : Marks.Tests B T) (p : (P.maps (restrict W T)).obj n) :
    (∃ q, ((A.label F).into _).app ((restriction W (A.realization F) T).app q) = p) ↔
    (A.valid T).has p := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ((A.select F T).app q).property
  intro h
  obtain ⟨d⟩ := A.contraction F t
  exact ⟨d.sectionMap.app ⟨p,h⟩,congrArg Subtype.val (d.right ⟨p,h⟩)⟩

end Marking
end Positive
end WeakUnits.Theta
