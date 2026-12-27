module
public import Geometry.RelativeUnits
public import Geometry.ExactLocalization

@[expose] public section

/-! # A relative retraction inducing an equivalence onto a full subquasicategory -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

open Joyal.Image (Linked Range Onto)
open Joyal.Prism (atPoint endAt Good)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
open Joyal.Image (FullImage Essential into incl)

variable {R : RelFun C D} {I : RelFun D C}

structure ReflectionData (R : RelFun C D) (I : RelFun D C) where
  unit : UnitTransformation R I
  fixed : ∀ y, weak C (unit.app ((localizer I).functor.obj y))
  comparison : UnitTransformation I R
  inverse : ∀ y, weak D (comparison.app y)

theorem ReflectionData.full (d : ReflectionData R I) :
    FullImage (inducedQuasi I) (inducedQuasi R) := by
  let _ := isQuasi C
  let _ := isQuasi D
  obtain ⟨p,e,l,r⟩ := descended _ _ d.unit
  exact Joyal.Image.recover p l r (on_models R I d.unit d.fixed e)
    (relative_unit _ _ d.comparison d.inverse)

theorem ReflectionData.image (d : ReflectionData R I) (x : Base C) :
    Range (inducedQuasi I) ((quasiUnit C).app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm x)) ↔
      IsIso ((intoHo C).map (d.unit.app x)) := by
  let _ := isQuasi C
  let _ := isQuasi D
  obtain ⟨p,e,l,r⟩ := descended _ _ d.unit
  refine (Joyal.Image.characterization p l r (on_models R I d.unit d.fixed e) _).trans ?_
  erw [← Joyal.Image.at_pre (quasiUnit C) p,e,at_unit]
  exact (iso_edge _).symm

theorem ReflectionData.fixed_iff (d : ReflectionData R I) (s : ExactMarks C) (x : Base C) :
    Range (inducedQuasi I) ((quasiUnit C).app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm x)) ↔
      weak C (d.unit.app x) := (d.image x).trans (s.homotopy _).symm

theorem quasiUnit_onto (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    Onto (quasiUnit C) := Joyal.Image.localization_onto (extension_test C)

theorem image_iff {I : RelFun D C} (x : (quasi C) _⦋0⦌) :
    Range (inducedQuasi I) x ↔
      ∃ y : Base D, Linked (X := quasi C)
        ((quasiUnit C).app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm ((localizer I).functor.obj y))) x := by
  have u (y : Base D) : (inducedQuasi I).app _ ((quasiUnit D).app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm y)) = (quasiUnit C).app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm ((localizer I).functor.obj y)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (quasiUnit_natural I) (op ⦋0⦌))
      (CategoryTheory.nerveEquiv.symm y)).trans ?_
    exact congrArg ((quasiUnit C).app (op ⦋0⦌)) (CategoryTheory.nerveMap_app_mk₀ (localizer I).functor y)
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨w,l⟩ := quasiUnit_onto D v
    obtain ⟨y,rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective w
    refine ⟨y,?_⟩
    erw [← u y]
    exact (l.map _).trans h
  rintro ⟨y,h⟩
  exact ⟨_,(congrArg (fun z => Linked (X := quasi C) z x) (u y)).mpr h⟩

end
end WeakUnits.Geometry.Localization
