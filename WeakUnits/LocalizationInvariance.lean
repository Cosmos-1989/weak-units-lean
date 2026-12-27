module
public import WeakUnits.LocalizationObjects

@[expose] public section

/-! # Equivalence on any pair of presentations detected by inverting functors -/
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

theorem criterion {g : Hom A B} (u : Presents i) (v : Presents j)
    (e : Homotopic (i.comp g) ((onOrdinary F).comp j)) :
    Invertible g ↔ Equivalence F := by
  constructor
  · intro k Z d
    exact (v.universal d).cancel_left (((k.before Z).zero.comp (u.universal d)).replace
      (local_square u.arrows v.arrows e Z))
  intro k
  refine Localization.Equivalence.invertible (G := CSS.Tests) ?_ u.complete v.complete
  intro Z d
  exact (u.universal d).cancel_right (((v.universal d).comp (k d)).replace
    (local_square u.arrows v.arrows e Z).symm)

theorem standard (F : RelFun C D) (h : Ids C) (k : Ids D) :
    Invertible (CSS.induced F) ↔ Equivalence F :=
  criterion (presents h) (presents k) (.refl _)

theorem unique {i : Hom (ordinary C) A} {j : Hom (ordinary C) B} {g : Hom A B}
    (u : Presents i) (v : Presents j) (e : Homotopic (i.comp g) j) : Invertible g :=
  (criterion (F := .identity C) u v e).mpr (fun {_} _ => .id _)

theorem Equivalence.via (d : Equivalence F) (u : Presents i) (v : Presents j)
    {g : Hom A B} (e : Homotopic (i.comp g) ((onOrdinary F).comp j)) : Invertible g :=
  (criterion u v e).mpr d

end MG

end
end WeakUnits.Rezk.Kan
