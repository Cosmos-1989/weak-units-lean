module
public import WeakUnits.TestedExtensions

@[expose] public section

/-! # From small diagram inverses to arbitrary complete Segal localizations -/
namespace WeakUnits.Rezk.Kan.MG.Universal
open Tamsamani Transfer
open Ordinary (Relative RelFun DiagramInverses)
noncomputable section
variable {C D : Relative.{1,0}} {A B Z : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B}
    {F : RelFun C D} {G : RelFun D C}

/-- The triangles on the two ordinary nerves commute by equality.
For other lifts only homotopy commutativity of these triangles is needed.
No global natural zigzag is assumed on the first relative category. -/
theorem diagram_comparison (h : DiagramInverses F G)
    (c : WeakLaws C) (d : WeakLaws D) (x : Ids C) (y : Ids D)
    (u : Localizes i) (v : Localizes j) :
    (∃ (f : Hom A B) (g : Hom B A),
      i.comp f = (onOrdinary F).comp j ∧ j.comp g = (onOrdinary G).comp i ∧
      Homotopic (Hom.id A) (f.comp g) ∧ Homotopic (Hom.id B) (g.comp f)) ∧
    ∀ (f : Hom A B) (g : Hom B A),
      Homotopic (i.comp f) ((onOrdinary F).comp j) →
      Homotopic (j.comp g) ((onOrdinary G).comp i) →
      Homotopic (Hom.id A) (f.comp g) ∧ Homotopic (Hom.id B) (g.comp f) := by
  have w : Paired F G := paired h c d x y
  obtain ⟨f,p⟩ := u.lift v F
  obtain ⟨g,q⟩ := v.lift u G
  have r : Homotopic (i.comp f) ((onOrdinary F).comp j) := by rw [p]; exact .refl _
  have s : Homotopic (j.comp g) ((onOrdinary G).comp i) := by rw [q]; exact .refl _
  exact ⟨⟨f,g,p,q,w.inverses u.presents v.presents r s⟩,
    fun _ _ => w.inverses u.presents v.presents⟩

end
end WeakUnits.Rezk.Kan.MG.Universal
