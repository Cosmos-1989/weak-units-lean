module
public import Geometry.FullTargetUnit

@[expose] public section

/-! # Passing a full-image test through a comparison of presentations -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable {X Y Z : SSet.{1}}
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
open Joyal.Image (Range Linked into incl Onto)
open Joyal (full fullLift)
open Cells.Native
variable {P : Base D → Prop}

theorem ImageTest.precompose [(weak E).IsMultiplicative] {I : RelFun D E}
    {Q : Base E → Prop} (d : ImageTest I Q)
    (k : Categorical (inducedQuasi F)) : ImageTest (F.follow I) Q := by
  let _ := isQuasi C
  let _ := isQuasi D
  let _ := isQuasi E
  have idE : Categorical (𝟙 (quasi E)) :=
    Rectangular.categorical_iso (CategoryTheory.Iso.refl (quasi E))
  have e : Related (inducedQuasi F ≫ inducedQuasi I)
      (inducedQuasi (F.follow I) ≫ 𝟙 (quasi E)) := by
    rw [Category.comp_id]
    exact composeQuasi F I
  exact ⟨(Joyal.Image.into_iff k idE e).mpr d.full,
    fun t => (Joyal.Image.range_square (Joyal.Image.onto_of_categorical k) idE e _).trans
      (d.membership t)⟩

theorem ImageTest.mapping_spaces (d : ImageTest F P) (a : IsLocalization (marked C) i)
    (b : IsLocalization (marked D) j) (v : OverFunctor F i j p) :
    Rectangular.FullyFaithfulDiagrams p := by
  let _ := a.target
  let _ := b.target
  exact Rectangular.FullyFaithfulDiagrams.of_image (d.transport a b v).1

/-- The essential image is computed by the property of representatives.
Its full subcategory receives the realization functor as a localization. -/
structure FullPresentation (F : RelFun C D) (P : Base D → Prop) : Prop where
  localizes : LocalizesInto F P
  recognizes : ∀ {Y : SSet.{1}} {j : original D ⟶ Y}, IsLocalization (marked D) j →
    ∀ t : Base D, RepresentsProperty j P (j.app _ (CategoryTheory.nerveEquiv.symm t)) ↔ P t
  comparisons : ∀ {X Y : SSet.{1}} {i : original C ⟶ X} {j : original D ⟶ Y},
    IsLocalization (marked C) i → IsLocalization (marked D) j →
      Extensions F i j ∧ ∀ {p}, OverFunctor F i j p →
        Rectangular.FullyFaithfulDiagrams p ∧
        (∃! q : X ⟶ targetOf j P, Categorical q ∧ q ≫ forgetProperty j P = p)

theorem ImageTest.presentation (d : ImageTest F P) : FullPresentation F P :=
  ⟨d.localizes, d.recognizes, fun a b =>
    ⟨extensions F a b,fun v => ⟨d.mapping_spaces a b v,d.factor a b v⟩⟩⟩

end
end WeakUnits.Geometry.Localization
