module
public import WeakUnits.ScriptIdentification
public import WeakUnits.CanonicalOccurrences

@[expose] public section

/-! # Written squares determine the occurrence map for every assembly -/
namespace WeakUnits.Rewriting.Syntax
open Marked
variable {P : Rules} {Z : Three P} {I J K L : Type} {d : Axis} {w : Slot}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}

variable {U V : Assembly Z} {f : U.Event → V.Event}

/-- A sequence of square exchanges on the written records recognizes
a derivation using substitution, rebracketing and interchange. The
source equation also covers empty histories. -/
theorem changes_iff :
    Assembly.Change U V f ↔ U.arrow.src = V.arrow.src ∧ Renames f U.record V.record := by
  constructor
  · intro m
    exact ⟨congrArg Cell3.src m.sound.1,turns_iff.mpr m.sound.2⟩
  rintro ⟨e,l⟩
  have k : Identifies U.record V.record f := turns_iff.mp l
  have a : U.arrow = V.arrow := Assembly.source_and_names e k
  obtain ⟨g,h,_⟩ := (Assembly.change_iff U V).mp a
  exact Identifies.unique U.realizes.enum V.realizes.enum h.sound.2 k ▸ h

theorem names_iff (a : Cell3 Z) (h : U.arrow = a) (f : U.Event → Register.Event a) :
    Renames f U.record (Register.history a) ↔ f = Register.indexAt U a h := by
  constructor
  · intro m
    exact ((changes_iff (U := U) (V := Register.display a) (f := f)).mpr ⟨congrArg Cell3.src h,m⟩).coherent
      (Register.changes U a h)
  rintro rfl
  exact (changes_iff.mp (Register.changes U a h)).2

theorem packed_join (X Y : Assembly Z) (e : Assembly.Fits d X Y) (s) :
    Packed d Y.arrow.src X.arrow.dst X.record Y.record s ↔
      s = (Assembly.join d X Y e).record :=
  packed_iff e X.realizes.runs Y.realizes.runs

end WeakUnits.Rewriting.Syntax
