module
public import Geometry.TargetProperty

@[expose] public section

/-! # The original nerve map localizes directly into the full target -/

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
open Joyal.Image (Range Linked into incl Onto)
open Joyal (full fullLift)
open Cells.Native
variable {P : Base D → Prop}

/-- Restriction to a full subquasicategory specified by a predicate on
target objects. Composing with the inclusion recovers the actual nerve
map followed by the chosen target unit, by equality. -/
def LocalizesInto (F : RelFun C D) (P : Base D → Prop) : Prop :=
  ∀ {Y : SSet.{1}} {j : original D ⟶ Y}, IsLocalization (marked D) j →
    ∃! f : original C ⟶ targetOf j P, IsLocalization (marked C) f ∧
      f ≫ forgetProperty j P = originalMap F ≫ j

variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

theorem ImageTest.factor (d : ImageTest F P) (a : IsLocalization (marked C) i)
    (b : IsLocalization (marked D) j) (v : OverFunctor F i j p) :
    ∃! q : X ⟶ targetOf j P, Categorical q ∧ q ≫ forgetProperty j P = p := by
  obtain ⟨k,t⟩ := d.transport a b v
  obtain ⟨q,w,e⟩ := through_target k (range_property b t)
  exact ⟨q, ⟨w,e⟩, fun _ h => (cancel_mono (forgetProperty j P)).mp (h.2.trans e.symm)⟩

theorem ImageTest.recognizes (d : ImageTest F P) (b : IsLocalization (marked D) j)
    (t : Base D) :
    RepresentsProperty j P (j.app _ (CategoryTheory.nerveEquiv.symm t)) ↔ P t := by
  obtain ⟨p,v⟩ := over_exists F (isLocalization C) b
  have h := (d.transport (isLocalization C) b v).2
  rw [← range_property b h]
  exact h t

theorem ImageTest.localizes (d : ImageTest F P) : LocalizesInto F P := by
  intro Y j b
  let _ := b.target
  let _ := Joyal.full_quasi (RepresentsProperty j P)
  obtain ⟨s,h,_⟩ := from_canonical b
  have e : quasiUnit C ≫ inducedQuasi F ≫ s = originalMap F ≫ j := by
    rw [← Category.assoc,quasiUnit_natural,Category.assoc,h]
  have v : OverFunctor F (quasiUnit C) j (inducedQuasi F ≫ s) := by
    unfold OverFunctor
    rw [e]
    exact Related.refl _
  obtain ⟨q,⟨w,k⟩,_⟩ := d.factor (isLocalization C) b v
  have t : (quasiUnit C ≫ q) ≫ forgetProperty j P = originalMap F ≫ j := by
    rw [Category.assoc,k,e]
  exact ⟨quasiUnit C ≫ q, ⟨((isLocalization C).post_iff q).mpr w,t⟩,
    fun _ l => (cancel_mono (forgetProperty j P)).mp (l.2.trans t.symm)⟩

end
end WeakUnits.Geometry.Localization
