module
public import WeakUnits.LocalizationClosure
public import WeakUnits.TestedDiagramComparison

@[expose] public section

/-! # Complete Segal comparison for diagram inverses with arbitrary markings -/
namespace WeakUnits.Rezk.Kan.MG.Universal
open Tamsamani Transfer
open Ordinary (Relative RelFun DiagramInverses)
noncomputable section
variable {C D : Relative.{1,0}} {A B : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B}
    {F : RelFun C D} {G : RelFun D C}
open Closure (widen)

theorem existence (C : Relative.{1,0}) :
    ∃ (A : Space.{1} 1) (i : Hom (ordinary C) A), Localizes i := by
  obtain ⟨A,i,h⟩ := exists_model (Closure.ids C)
  exact ⟨A,(widen C).comp i,Closure.localizes_widen.mpr h⟩

/-- No cancellation or closure assumptions on the two markings. -/
theorem comparison (h : DiagramInverses F G)
    (u : Localizes i) (v : Localizes j) :
    (∃ (f : Hom A B) (g : Hom B A),
      i.comp f = (onOrdinary F).comp j ∧ j.comp g = (onOrdinary G).comp i ∧
      Homotopic (Hom.id A) (f.comp g) ∧ Homotopic (Hom.id B) (g.comp f)) ∧
    ∀ (f : Hom A B) (g : Hom B A),
      Homotopic (i.comp f) ((onOrdinary F).comp j) →
      Homotopic (j.comp g) ((onOrdinary G).comp i) →
      Homotopic (Hom.id A) (f.comp g) ∧ Homotopic (Hom.id B) (g.comp f) := by
  obtain ⟨⟨f,g,l,r,w⟩,t⟩ := diagram_comparison (Closure.close_diagrams h)
    (Closure.laws C) (Closure.laws D) (Closure.ids C) (Closure.ids D)
    (Closure.localizes_forget.mpr u) (Closure.localizes_forget.mpr v)
  exact ⟨⟨f,g,congrArg (Hom.comp (widen C)) l,congrArg (Hom.comp (widen D)) r,w⟩,
    fun p q a b => t p q (a.pre (Closure.forget C)) (b.pre (Closure.forget D))⟩

end
end WeakUnits.Rezk.Kan.MG.Universal
