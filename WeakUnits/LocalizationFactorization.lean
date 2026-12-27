module
public import WeakUnits.LocalizationInvariance

@[expose] public section

/-! # Functoriality up to homotopy for arbitrary complete presentations -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {A B Z : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B} {F : RelFun C D}

theorem Presents.factors (u : Presents i) (d : CSS.Complete Z)
    {f : Hom (ordinary C) Z} (h : InvertsMarks f) :
    ∃ b : Hom A Z, Homotopic (i.comp b) f := by
  let a := land (name f) (U := selected (marks C) Z) (fun _ x k _ => h x k)
  obtain ⟨s,_,q⟩ := u.universal d
  exact ⟨value (a.comp s),((q.pre a).symm.post (incl _)).values⟩

theorem Presents.reflect (u : Presents i) (d : CSS.Complete Z) {f g : Hom A Z}
    (h : Homotopic (i.comp f) (i.comp g)) : Homotopic f g := by
  have k : Homotopic ((name f).comp (testMap u.arrows Z)) ((name g).comp (testMap u.arrows Z)) :=
    Closed.reflect (selected_closed _ _) h.names
  exact ((u.universal d).reflect k).values

theorem induced (F : RelFun C D) (u : Presents i) (v : Presents j) :
    ∃ g : Hom A B, Homotopic (i.comp g) ((onOrdinary F).comp j) ∧
      ∀ g' : Hom A B, Homotopic (i.comp g') ((onOrdinary F).comp j) → Homotopic g' g := by
  have k : InvertsMarks ((onOrdinary F).comp j) :=
    fun x h => v.arrows _ (carries F x h)
  obtain ⟨g,e⟩ := u.factors v.complete k
  exact ⟨g,e,fun _ t => u.reflect v.complete (t.trans e.symm)⟩

theorem Equivalence.induced (d : Equivalence F) (u : Presents i) (v : Presents j) :
    ∃ g : Hom A B, Homotopic (i.comp g) ((onOrdinary F).comp j) ∧ Invertible g := by
  obtain ⟨g,h,_⟩ := MG.induced F u v
  exact ⟨g,h,d.via u v h⟩

theorem compare_presentations {j : Hom (ordinary C) B} (u : Presents i) (v : Presents j) :
    ∃ g : Hom A B, Homotopic (i.comp g) j ∧ Invertible g :=
  Equivalence.induced (F := .identity C) (fun {_} _ => .id _) u v

end MG

end
end WeakUnits.Rezk.Kan
