module
public import WeakUnits.LocalizedPointTransport
public import WeakUnits.TransportMappingFamilies

@[expose] public section

/-! # Transport of postcomposition and precomposition by relative functors -/
namespace WeakUnits.Rezk.Kan.MG
open Ordinary (Relative RelFun)
open Tamsamani Transfer
open Enriched.ViaModels (testCone testCocone)
noncomputable section
variable {A B : Relative.{1,0}} (F : RelFun A B) (h : Ids A) (j : Ids B)
    {X Y Z : A.Obj}

theorem after_action (X : A.Obj) (g : A.Hom Y Z) :
    Homotopic ((after h X g).comp (action F h j X Z))
      ((action F h j X Y).comp (after j (F.obj X) (F.map g))) := by
  refine ((product_action F h j X Y Z).equation.pre (putRight h X g)).trans ?_
  have e : (putRight h X g).comp (prodMap (action F h j X Y) (action F h j Y Z)) =
      (action F h j X Y).comp (putRight j (F.obj X) (F.map g)) :=
    Hom.ext fun {_ k} _ => Prod.ext rfl (action_point F h j g k)
  have d := congrArg (fun a => a.comp (localizedProduct j (F.obj X) (F.obj Y) (F.obj Z))) e
  exact d.symm ▸ Homotopic.refl _

theorem before_action (f : A.Hom X Y) (Z : A.Obj) :
    Homotopic ((before h f Z).comp (action F h j X Z))
      ((action F h j Y Z).comp (before j (F.map f) (F.obj Z))) := by
  refine ((product_action F h j X Y Z).equation.pre (putLeft h f Z)).trans ?_
  have e : (putLeft h f Z).comp (prodMap (action F h j X Y) (action F h j Y Z)) =
      (action F h j Y Z).comp (putLeft j (F.map f) (F.obj Z)) :=
    Hom.ext fun {_ k} _ => Prod.ext (action_point F h j f k) rfl
  have d := congrArg (fun a => a.comp (localizedProduct j (F.obj X) (F.obj Y) (F.obj Z))) e
  exact d.symm ▸ Homotopic.refl _

end
end WeakUnits.Rezk.Kan.MG
