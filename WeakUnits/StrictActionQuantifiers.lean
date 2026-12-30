module
public import WeakUnits.StrictActionProducts

@[expose] public section

/-! # Proposition 14.2 with the actual strict product actions and both quantifiers -/
namespace WeakUnits.Cells.Native.J
noncomputable section
open Tower (Strict)
open Tower.Coord
variable {width : Nat} {B : Type} {d n : Nat} {S : Signature B d width}
    {A : Layer S} {a : B} {U : Tower width A.next n} {h : d < width}
    {x : A.X a} {e : d+1+n ≤ width} {q : U.layer.X (bd x x)}
open Tower.Tensor
namespace Actions
/-- The two products give strict spans even before asking whether
the actions are equivalences. One passing selector at the object
also identifies the class by the ordinary identity test. -/
theorem proposition_14_2 [UpToFour width]
    {R : Rules width} (law : R.Laws) (r : Cellular U) (g : ClosedAt h U a)
    (e : d+1+n ≤ width) (q : Cells.Hom U.layer x x) :
    Nonempty (Choice e U q) ∧
    (∀ (t : Choice e U q) (y : A.X a),
      (leftSpan R h t y).Regular ∧ (rightSpan R h t y).Regular) ∧
    (∀ t : Choice e U q, intrinsicUnit h e q ↔ translationTest R h t) ∧
    (intrinsicUnit h e q ↔ ∃ t : Choice e U q, translationTest R h t) ∧
    (intrinsicUnit h e q ↔ ∀ t : Choice e U q, translationTest R h t) ∧
    (∀ p : Cells.Hom U.layer x x, intrinsicUnit h e p →
      (UnitCell h U q ↔ intrinsicUnit h e q) ∧
      (equivalent U (bd x x) q p ↔ intrinsicUnit h e q)) := by
  obtain ⟨t,_,p,_,_,c⟩ := strict_spans r g e q
  have compare (s : Choice e U q) := (p s).trans
    ((translation_iff r g s).trans (test r g law s).symm)
  obtain ⟨s⟩ := t
  exact ⟨⟨s⟩,fun z y => ⟨left_regular r g law z y,right_regular r g law z y⟩,
    compare,⟨fun k => ⟨s,(compare s).mp k⟩,fun ⟨z,k⟩ => (compare z).mpr k⟩,
    ⟨fun k z => (compare z).mp k,fun k => (compare s).mpr (k s)⟩,c⟩

end Actions
end
end WeakUnits.Cells.Native.J
