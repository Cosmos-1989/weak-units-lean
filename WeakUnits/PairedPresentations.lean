module
public import WeakUnits.PairedLocalization

@[expose] public section

/-! # Mutual inverses on arbitrary complete Segal presentations -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun DiagramInverses)
variable {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
    {Z : Space.{1} 1}
noncomputable section

variable {A B : Space.{1} 1} {i : Hom (ordinary C) A} {j : Hom (ordinary D) B}
    {f : Hom A B} {g : Hom B A}

theorem Paired.at_map (d : Paired F G) (k : CSS.Complete A) (e : InvertsMarks i) :
    Homotopic i ((onOrdinary F).comp ((onOrdinary G).comp i)) := by
  let t := land (name i) (U := selected (marks C) A) (fun _ x h _ => e x h)
  exact (((d k).2.pre t).post (incl _)).values

theorem Paired.unit (d : Paired F G) (u : Presents i)
    (p : Homotopic (i.comp f) ((onOrdinary F).comp j))
    (q : Homotopic (j.comp g) ((onOrdinary G).comp i)) : Homotopic (Hom.id A) (f.comp g) :=
  u.reflect u.complete ((d.at_map u.complete u.arrows).trans
    ((p.post g).trans (q.pre (onOrdinary F))).symm)

/-- Any two maps induced by this pair of functors are homotopy
inverses, independently of the chosen presentations and extensions. -/
theorem Paired.inverses (d : Paired F G) (u : Presents i) (v : Presents j)
    (p : Homotopic (i.comp f) ((onOrdinary F).comp j))
    (q : Homotopic (j.comp g) ((onOrdinary G).comp i)) :
    Homotopic (Hom.id A) (f.comp g) ∧ Homotopic (Hom.id B) (g.comp f) :=
  ⟨d.unit u p q,Paired.unit d.swap v q p⟩

theorem Paired.presentations (d : Paired F G) (u : Presents i) (v : Presents j) :
    ∃ (f : Hom A B) (g : Hom B A),
      Homotopic (i.comp f) ((onOrdinary F).comp j) ∧
      Homotopic (j.comp g) ((onOrdinary G).comp i) ∧
      Homotopic (Hom.id A) (f.comp g) ∧ Homotopic (Hom.id B) (g.comp f) := by
  obtain ⟨f,p,_⟩ := induced F u v
  obtain ⟨g,q,_⟩ := induced G v u
  exact ⟨f,g,p,q,d.inverses u v p q⟩

end
end WeakUnits.Rezk.Kan.MG
