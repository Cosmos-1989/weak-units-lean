module
public import WeakUnits.ExactHeightLabels

@[expose] public section

/-! # Every subpresheaf of the empty extension comes from a unique old subpresheaf -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
variable {n k : Nat}
variable {x y z : Shapes n} {X Y : SetPre (siteCat n)}
    {A B D : Part X} {T : Pre (siteCat (n+1))}

def trim (Q : Part (extend X)) : Part X where
  has := by
    intro i
    cases i with
    | none => exact fun _ => False
    | some x => exact fun t => Q.has (Value.tag x t)
  stable := by
    rintro i (_|y) f t h
    · exact False.elim h
    cases i with
    | none => cases f
    | some x =>
      have r := Q.stable (up (x := x) (y := y) f) (s := Value.tag y t) h
      exact (congrArg Q.has (act_tag (X := X) (x := x) (y := y) f t)).mp r

theorem recover (Q : Part (extend X)) : raise (trim Q) = Q := by
  apply Part.ext
  rintro _ ⟨_,_⟩
  exact Iff.rfl

theorem one_onto (e : EmptyEnd X) : Function.Surjective (one X e T).part :=
  fun Q => ⟨trim Q,recover Q⟩

theorem change_onto {C : Cat} {X Y : SetPre C} (u : SetIso X Y) (V : Pre C) :
    Function.Surjective (change u V).part := by
  intro Q
  refine ⟨image u.symm Q,Part.ext ?_⟩
  intro x t
  exact Iff.of_eq (congrArg Q.has (u.right t))

theorem part_injective {C D : Cat} {X : SetPre C} {Y : SetPre D} {V : Pre C} {R : Pre D}
    (I : Domains X V Y R) : Function.Injective I.part := by
  intro A B h
  have i : Below A B := I.reflect (by rw [h]; exact fun _ => id)
  have j : Below B A := I.reflect (by rw [h]; exact fun _ => id)
  exact Part.ext fun t => ⟨i t,j t⟩

theorem onto {Z : SetPre (siteCat (n+1))} (s : Slice X Z)
    (j : EmptyEnd X) (k : EmptyEnd Z) (h : Z.obj (peak (n+1)) → False) :
    Function.Surjective (s.domains j k h T).part :=
  by
    intro Q
    obtain ⟨P,rfl⟩ := change_onto (s.identify k h) T Q
    obtain ⟨A,rfl⟩ := one_onto (T := T) j P
    exact ⟨A,rfl⟩

end
end WeakUnits.Theta.Positive.PureSite.Extension
