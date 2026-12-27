module
public import Geometry.RelativeFamilies
public import Geometry.BisimplicialComparison
public import WeakUnits.HorizontalNerve

@[expose] public section

/-! # The horizontal source as the discrete Mathlib nerve -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Chain)
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {H Z : Diagram.{1}} {m n k : ℕ}

def chain (x : Chain C m) : ComposableArrows (Base C) m where
  obj i := ⟨x.point i⟩
  map f := x.arrow (leOfHom f)
  map_id _ := x.unit _
  map_comp f g := (x.law (leOfHom f) (leOfHom g)).symm

def string (F : ComposableArrows (Base C) m) : Chain C m where
  point i := (F.obj i).val
  arrow h := F.map (homOfLE h)
  unit _ := F.map_id _
  law h k := (F.map_comp (homOfLE h) (homOfLE k)).symm

def ordinary (C : Relative.{1,0}) : Diagram.{1} :=
  CategoryTheory.nerve (Base C) ⋙ CategoryTheory.Functor.const SimplexCategoryᵒᵖ

def chains (C : Relative.{1,0}) (m : ℕ) : Chain C m ≃ ComposableArrows (Base C) m where
  toFun := chain
  invFun := string
  left_inv _ := rfl
  right_inv _ := Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

def plain (C : Relative.{1,0}) : write (Rezk.Kan.MG.ordinary C) ≅ ordinary C :=
  NatIso.ofComponents (fun a =>
    NatIso.ofComponents (fun _ => (chains C a.unop.len).toIso) (fun _ => rfl)) (by
      intro a b d
      apply SSet.hom_ext
      intro s
      apply ConcreteCategory.hom_ext
      intro x
      exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))

def ordinaryMap (F : RelFun C D) : ordinary C ⟶ ordinary D :=
  Functor.whiskerRight (CategoryTheory.nerveMap (localizer F).functor)
    (CategoryTheory.Functor.const SimplexCategoryᵒᵖ)

theorem plain_natural (F : RelFun C D) :
    induced (Rezk.Kan.MG.onOrdinary F) ≫ (plain D).hom =
    (plain C).hom ≫ ordinaryMap F := by
  apply hom_ext
  intro a b x
  exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

theorem square (F : RelFun C D) :
    (plain C).inv ≫ induced (Rezk.Kan.MG.onOrdinary F) =
      ordinaryMap F ≫ (plain D).inv := by
  rw [Iso.inv_comp_eq,← Category.assoc,← plain_natural,Category.assoc,
    Iso.hom_inv_id,Category.comp_id]

end
end WeakUnits.Geometry.Localization
