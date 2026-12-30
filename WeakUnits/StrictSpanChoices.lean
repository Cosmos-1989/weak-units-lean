module
public import WeakUnits.TranslationCriterion

@[expose] public section

/-! # Strict spans, selector independence and identification of the unit class -/
namespace WeakUnits.Cells.Native.J
noncomputable section
open Tower (Strict)
open Tower.Coord
variable {width : Nat} {B : Type} {d n : Nat} {S : Signature B d width}
    {A : Layer S} {a : B} {U : Tower width A.next n} {h : d < width}
    {x : A.X a} {e : d+1+n ≤ width} {q : U.layer.X (bd x x)}
/-- The two products give strict spans even before asking whether
the actions are equivalences. One passing selector at the object
also identifies the class by the ordinary identity test. -/
theorem strict_spans [UpToFour width] (r : Cellular U) (g : ClosedAt h U a)
    (e : d+1+n ≤ width) (q : Cells.Hom U.layer x x) :
    Nonempty (Choice e U q) ∧
    (∀ (t : Choice e U q) (y : A.X a),
      (leftSpan h t y).Regular ∧ (rightSpan h t y).Regular) ∧
    (∀ t : Choice e U q, intrinsicUnit h e q ↔ translationTest h t) ∧
    (intrinsicUnit h e q ↔ ∃ t : Choice e U q, translationTest h t) ∧
    (intrinsicUnit h e q ↔ ∀ t : Choice e U q, translationTest h t) ∧
    (∀ p : Cells.Hom U.layer x x, intrinsicUnit h e p →
      (UnitCell h U q ↔ intrinsicUnit h e q) ∧
      (equivalent U (bd x x) q p ↔ intrinsicUnit h e q)) := by
  obtain ⟨t⟩ := selector_exists e (inner_bound e) r q
  have forEach (s : Choice e U q) : intrinsicUnit h e q ↔ passes h s :=
    ⟨fun k => (strict_choices r g e q).mp k s,fun k => ⟨s,k⟩⟩
  have compare (s : Choice e U q) := (forEach s).trans (translation_iff r g s).symm
  refine ⟨⟨t⟩,fun s y => ⟨left_regular r g s y,right_regular r g s y⟩,compare,
    ⟨fun k => ⟨t,(compare t).mp k⟩,fun ⟨s,v⟩ => (compare s).mpr v⟩,
    ⟨fun k s => (compare s).mp k,fun k => (compare t).mpr (k t)⟩,?_⟩
  rintro p ⟨s,v⟩
  obtain ⟨l,m⟩ := unit_class r g s v q t
  exact ⟨l.symm.trans (forEach t).symm,m.symm.trans (forEach t).symm⟩

end
end WeakUnits.Cells.Native.J
