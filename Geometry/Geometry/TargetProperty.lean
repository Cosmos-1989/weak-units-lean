module
public import Geometry.ArbitraryImage

@[expose] public section

/-! # The full target cut out by a property of the original complete objects -/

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

/-- The predicate is given on original objects, independently of the
functor under study. Take its closure under equivalences in the chosen model. -/
def RepresentsProperty (j : original D ⟶ Y) (P : Base D → Prop) (y : Y _⦋0⦌) : Prop :=
  ∃ t : Base D, P t ∧ Linked (X := Y) (j.app _ (CategoryTheory.nerveEquiv.symm t)) y

abbrev targetOf (j : original D ⟶ Y) (P : Base D → Prop) : SSet.{1} :=
  full (RepresentsProperty j P)

abbrev forgetProperty (j : original D ⟶ Y) (P : Base D → Prop) : targetOf j P ⟶ Y :=
  (full (RepresentsProperty j P)).ι

theorem closed_property (j : original D ⟶ Y) (P : Base D → Prop) :
    Joyal.Image.ClosedUnderIso (RepresentsProperty j P) := by
  intro x y h
  constructor
  · rintro ⟨t,k,l⟩
    exact ⟨t,k,l.trans h⟩
  rintro ⟨t,k,l⟩
  exact ⟨t,k,l.trans h.symm⟩

theorem through_target {H : Y _⦋0⦌ → Prop}
    (k : Categorical (into p)) (e : Range p = H) :
    ∃ s : X ⟶ (full H : SSet), Categorical s ∧ s ≫ (full H).ι = p := by
  subst H
  exact ⟨into p,k,rfl⟩

variable [(weak D).IsMultiplicative]

theorem range_property (b : IsLocalization (marked D) j)
    (d : ∀ t : Base D, Range p (j.app _ (CategoryTheory.nerveEquiv.symm t)) ↔ P t) :
    Range p = RepresentsProperty j P := by
  funext y
  apply propext
  constructor
  · intro h
    obtain ⟨t,k⟩ := objects_onto b y
    exact ⟨t,(d t).mp ((Joyal.Image.range_closed p k).mpr h),k⟩
  rintro ⟨t,k,m⟩
  exact (Joyal.Image.range_closed p m).mp ((d t).mpr k)

end
end WeakUnits.Geometry.Localization
