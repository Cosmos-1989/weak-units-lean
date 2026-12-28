module
public import Geometry.EquivalentSquares
public import Geometry.LocalizationCriteria

@[expose] public section

/-! # Induced functors in arbitrary models of the two localizations -/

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

/-- The square specifying the action of a relative functor in two chosen
localizations. Its witness is an invertible transformation. -/
def OverFunctor (F : RelFun C D) (i : original C ⟶ X) (j : original D ⟶ Y)
    (p : X ⟶ Y) : Prop :=
  Related (i ≫ p) (originalMap F ≫ j)

theorem over_exists (F : RelFun C D)
    (a : IsLocalization (marked C) i) (b : IsLocalization (marked D) j) :
    ∃ p, OverFunctor F i j p := by
  let _ := b.target
  exact a.factor (f := originalMap F ≫ j) (fun e h => b.arrows _ (carries F e h))

theorem OverFunctor.unique (a : IsLocalization (marked C) i)
    (b : IsLocalization (marked D) j) {p' : X ⟶ Y}
    (u : OverFunctor F i j p) (v : OverFunctor F i j p') : Related p p' := by
  let _ := b.target
  exact a.uniqueness (Related.trans u (Related.symm v))

variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

theorem from_canonical (a : IsLocalization (marked C) i) :
    ∃ r : quasi C ⟶ X, quasiUnit C ≫ r = i ∧ Categorical r := by
  let _ := a.target
  obtain ⟨r, e⟩ := (extends_quasi i).mp a.arrows
  exact ⟨r, e, ((isLocalization C).post_iff r).mp (by rw [e]; exact a)⟩

theorem OverFunctor.natural (b : IsLocalization (marked D) j)
    {r : quasi C ⟶ X} {s : quasi D ⟶ Y}
    (e : quasiUnit C ≫ r = i) (t : quasiUnit D ≫ s = j)
    (u : OverFunctor F i j p) :
    Related (r ≫ p) (inducedQuasi F ≫ s) := by
  let _ := b.target
  apply (isLocalization C).uniqueness
  rw [← Category.assoc, e, ← Category.assoc, quasiUnit_natural, Category.assoc, t]
  exact u

theorem OverFunctor.categorical_iff (a : IsLocalization (marked C) i)
    (b : IsLocalization (marked D) j) (u : OverFunctor F i j p) :
    Categorical p ↔ MG.Equivalence F := by
  obtain ⟨r,e,l⟩ := from_canonical a
  obtain ⟨s,t,k⟩ := from_canonical b
  have d := Joyal.equivalent_categorical (u.natural b e t)
  rw [equivalent_iff]
  exact ⟨fun h => Joyal.Marked.cancel_right k (d.mp (Joyal.Marked.test_comp l h)),
    fun h => Joyal.Marked.cancel_left l (d.mpr (Joyal.Marked.test_comp h k))⟩

end
end WeakUnits.Geometry.Localization
