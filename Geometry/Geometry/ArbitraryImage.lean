module
public import Geometry.FullImageFibres
public import Geometry.IndependentTheorems
public import Geometry.FullTargetComparison

@[expose] public section

/-! # Computing the essential image of an extension in any localization -/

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

theorem objects_onto (a : IsLocalization (marked C) i) (z : X _⦋0⦌) :
    ∃ t : Base C, Linked (X := X) (i.app _ (CategoryTheory.nerveEquiv.symm t)) z := by
  let _ := a.target
  let _ := isQuasi C
  obtain ⟨r,e,d⟩ := from_canonical a
  obtain ⟨v,k⟩ := Joyal.Image.onto_of_categorical d z
  obtain ⟨x,h⟩ := quasiUnit_onto C v
  obtain ⟨t,rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective x
  rw [← e]
  exact ⟨t,(h.map r).trans k⟩

/-- The test on original objects before changing either model. -/
structure ImageTest (F : RelFun C D) (P : Base D → Prop) : Prop where
  full : Categorical (into (inducedQuasi F))
  membership : ∀ t : Base D, Range (inducedQuasi F)
    ((quasiUnit D).app _ (CategoryTheory.nerveEquiv.symm t)) ↔ P t

theorem ImageTest.transport (h : ImageTest F P) (a : IsLocalization (marked C) i)
    (b : IsLocalization (marked D) j) (v : OverFunctor F i j p) :
    Categorical (into p) ∧
      ∀ t : Base D, Range p (j.app _ (CategoryTheory.nerveEquiv.symm t)) ↔ P t := by
  let _ := a.target
  let _ := b.target
  let _ := isQuasi C
  let _ := isQuasi D
  obtain ⟨r,e,w⟩ := from_canonical a
  obtain ⟨s,t,k⟩ := from_canonical b
  have q := v.natural b e t
  refine ⟨(Joyal.Image.into_iff w k q).mp h.full,?_⟩
  intro d
  rw [← t]
  exact (Joyal.Image.range_square (Joyal.Image.onto_of_categorical w) k q _).symm.trans
    (h.membership d)

end
end WeakUnits.Geometry.Localization
