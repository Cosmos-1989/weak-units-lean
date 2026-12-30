module
public import Geometry.LocalizedNaturalTheorem
public import Geometry.LocalizedComparisonTheorem
public import Geometry.PureFamilyRepresentatives

@[expose] public section

/-! # Coherent comparison is intrinsic to the evaluated diagram class -/
namespace WeakUnits.Geometry.Sites.Diagrams.Families.Universal
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Source Parts StrictAction Sides)
open Theta.Indexed.Computads Theta.Indexed.CellLevel
open Theta.Positive.PureSite.Extension
open Cells Cells.Native Cells.Native.Levels
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure} {Z : Source (Index J) (siteCat 4)}

open Categories (Base)
open scoped WeakUnits.Geometry.Localization.Intrinsic
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
variable {K : SSet.{1}} {i : WeakUnits.Geometry.Localization.original (PureAmbient.diagrams (PureSite.arrows 4)) ⟶ K}
open PureAmbient.Families
open Prescribed.Universal (IsComparison comparison_iff)
variable {A : J ⥤ Base Algebraic.source}
    {L : SSet.{1}} {j : WeakUnits.Geometry.Localization.original (PureAmbient.Families.family J (PureSite.arrows 4)) ⟶ L}
theorem recover_inverse (R : Pure) :
    eqToHom (Prescribed.recover R).symm = (recoverPositive R).inv := by
  have h : ∃ X : Space (PureSite.arrows 4), positive X = R :=
    ⟨_, Prescribed.rebuild_positive R⟩
  obtain ⟨X,rfl⟩ := h
  rfl

/-- The genuine value of the natural comparison agrees with
the label of the evaluated arrow, including the transport of the target. -/
theorem mark_eq (p : Diagrams.pureNerve A ⟶ T) (x : J) :
    (naturalLabels A T p).mark x =
      Prescribed.label (P := (A.obj x).val.val) (Z := T.obj x) (p.app x) := by
  unfold Prescribed.label
  rw [recover_inverse]
  apply Site.NatMap.ext
  rintro (_ | t) u
  · exact Empty.elim u
  rfl

/-- Evaluation at each index is an invariant of the original
diagram class, with no compatibility demanded of the chosen local witnesses. -/
theorem intrinsic_iff (m : IsLocalization (marked _) i) (n : IsLocalization (marked _) j)
    (h : PositiveFibrant T) {a : ArrowAt j (Diagrams.pureNerve A) T}
    {p : Diagrams.pureNerve A ⟶ T} (e : ClassOf a p) (x : J) :
    IsComparison (P := (A.obj x).val.val) (Z := T.obj x) (PureAmbient.Families.restrict n m a x) ↔
      Indexed.ComponentComparison ((naturalLabels A T p).mark x) := by
  rw [mark_eq]
  exact ⟨fun c => (comparison_iff m (PureAmbient.at_index h x) _).mp c _ (e.app n m x),
    fun c => ⟨p.app x, e.app n m x, c⟩⟩

end
end WeakUnits.Geometry.Sites.Diagrams.Families.Universal
