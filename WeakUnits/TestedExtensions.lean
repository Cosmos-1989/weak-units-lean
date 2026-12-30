module
public import WeakUnits.TestedLocalization

@[expose] public section

/-! # Strict lifts between arbitrary marked complete Segal presentations -/
namespace WeakUnits.Rezk.Kan.MG.Universal
open Tamsamani Transfer
open Ordinary (Relative RelFun DiagramInverses)
noncomputable section
variable {C D : Relative.{1,0}} {A B Z : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B}
    {F : RelFun C D} {G : RelFun D C}

theorem of_trivial (c : CSS.Complete A) (v : InvertsMarks i)
    (h : ∀ {Z : Space.{1} 1}, CSS.Complete Z → Trivial (testMap v Z)) :
    Localizes i := by
  refine ⟨target.mpr c,?_⟩
  intro Z k T U a b m
  have d := target.mp k
  constructor
  · rintro ⟨p,_,rfl⟩
    exact valid d v p
  intro t
  let g := land (enclose b) (lands d b t)
  have r : (enclose a).comp (testMap v Z) = (incl U).comp g :=
    Hom.ext fun x => Subtype.ext (app_eq (congrArg enclose m) x)
  obtain ⟨w,l,q⟩ := h d ⟨T,U⟩ trivial _ _ r
  have u : w.comp (restrict i Z) = enclose b :=
    congrArg (fun f => Hom.comp f (incl (selected (marks C) Z))) q
  exact ⟨unpack w,(congrArg unpack l).trans (unpack_enclose _),
    (congrArg unpack u).trans (unpack_enclose _)⟩

theorem exists_model (h : Ids C) :
    ∃ (A : Space.{1} 1) (i : Hom (ordinary C) A), Localizes i :=
  ⟨_,localize h,of_trivial (CSS.isComplete C) (localizes_arrows h) (fun d => localization h d)⟩

theorem Localizes.lift (u : Localizes i) (v : Localizes j) (F : RelFun C D) :
    ∃ f : Hom A B, i.comp f = (onOrdinary F).comp j := by
  let k := (onOrdinary F).comp j
  have d : InvertsMarks k := fun x h => v.inverts _ (carries F x h)
  let g := land (name k) (U := selected (marks C) B) (fun _ x h _ => d x h)
  obtain ⟨s,r⟩ := section_of_lifts (u.trivial (target.mp v.1)).lifts
  refine ⟨value (g.comp s),?_⟩
  have e : ((g.comp s).comp (testMap u.inverts B)).comp (incl _) = name k :=
    Hom.ext fun x => congrArg Subtype.val (r (g.app x))
  exact congrArg value e

end
end WeakUnits.Rezk.Kan.MG.Universal
