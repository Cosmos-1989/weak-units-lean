module
public import WeakUnits.StrictActionTests

@[expose] public section

/-! # Strict product equations compute the same tests as the recursive cell operations -/
namespace WeakUnits.Cells.Native.J
noncomputable section
open Tower (Strict)
open Tower.Coord
variable {width : Nat} {B : Type} {d n : Nat} {S : Signature B d width}
    {A : Layer S} {a : B} {U : Tower width A.next n} {h : d < width}
    {x : A.X a} {e : d+1+n ≤ width} {q : U.layer.X (bd x x)}
open Tower.Tensor
namespace Actions
/-- The recursive rules have one solution in every width. -/
theorem rules (w : Nat) : ∃ r : Rules w, r.Laws ∧ ∀ s : Rules w, s.Laws → s = r :=
  ⟨Rules.standard w,Rules.laws w,fun _ hs => Rules.unique hs (Rules.laws w)⟩

theorem left_regular [UpToFour width] (r : Cellular U) (g : ClosedAt h U a)
    {R : Rules width} (law : R.Laws) (t : Choice e U q) (y : A.X a) :
    (leftSpan R h t y).Regular := by
  rw [Rules.unique law (Rules.laws _)]
  obtain ⟨a,b,c,d,f⟩ := J.left_regular r g t y
  exact ⟨a,covers_of b,c,d,f⟩

theorem right_regular [UpToFour width] (r : Cellular U) (g : ClosedAt h U a)
    {R : Rules width} (law : R.Laws) (t : Choice e U q) (y : A.X a) :
    (rightSpan R h t y).Regular := by
  rw [Rules.unique law (Rules.laws _)]
  obtain ⟨a,b,c,d,f⟩ := J.right_regular r g t y
  exact ⟨a,covers_of b,c,d,f⟩

theorem test [UpToFour width] (r : Cellular U) (g : ClosedAt h U a)
    {R : Rules width} (law : R.Laws) (t : Choice e U q) :
    translationTest R h t ↔ passes h t := by
  rw [Rules.unique law (Rules.laws _)]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun y => ?_) (forall_congr' fun y => ?_))
  · exact ⟨fun p => (left_translation h t y).mp p.2,
      fun v => ⟨left_regular r g (Rules.laws _) t y,(left_translation h t y).mpr v⟩⟩
  exact ⟨fun p => (right_translation h t y).mp p.2,
    fun v => ⟨right_regular r g (Rules.laws _) t y,(right_translation h t y).mpr v⟩⟩

end Actions
end
end WeakUnits.Cells.Native.J
