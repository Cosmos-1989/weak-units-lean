module
public import WeakUnits.EnrichedTriangles
public import WeakUnits.OriginalMappingEquivalence

@[expose] public section

/-! # Compatibility of the comparison with the Segal product on full mapping spaces -/

namespace WeakUnits.Rezk.Kan.Enriched
open Tamsamani Transfer
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {X Y Z : (diagrams M).Obj}
open MG

theorem realizes_mul (X Y Z : (diagrams M).Obj) :
    Triangle.Preserves (CSS.complete (strings M)) (multiply X Y Z)
      (realizeMaps X Y) (realizeMaps Y Z) (realizeMaps X Z) := by
  let g := CSS.unit (strings M)
  let u := Triangle.send g (x := vertex X) (y := vertex Y) (t := vertex Z) rfl rfl rfl
  have e : u.comp (Triangle.long (atObject X) (atObject Y) (atObject Z)) =
      (Triangle.long (vertex X) (vertex Y) (vertex Z)).comp (onArrows g (vertex X) (vertex Z)) :=
    Triangle.send_side g (x := vertex X) (y := vertex Y) (t := vertex Z) 0 2 (by decide)
      (e := rfl) (v := rfl) rfl rfl rfl
  have h : u.comp (Triangle.spine (atObject X) (atObject Y) (atObject Z)) =
      (Triangle.spine (vertex X) (vertex Y) (vertex Z)).comp
        (prodMap (onArrows g (vertex X) (vertex Y)) (onArrows g (vertex Y) (vertex Z))) :=
    Triangle.send_spine g (x := vertex X) (y := vertex Y) (t := vertex Z) rfl rfl rfl
  have a := (congrArg (Hom.comp (triangle X Y Z)) e).trans
    (congrArg (fun v => Hom.comp v (onArrows g (vertex X) (vertex Z))) (triangle_long X Y Z))
  have b := (congrArg (Hom.comp (triangle X Y Z)) h).trans
    (congrArg (fun v => Hom.comp v
      (prodMap (onArrows g (vertex X) (vertex Y)) (onArrows g (vertex Y) (vertex Z))))
        (triangle_sides X Y Z))
  have s := Triangle.any_filler (CSS.complete (strings M)) ((triangle X Y Z).comp u)
  erw [a,b] at s
  exact s

theorem direct_mul (P : Theory M) (v : MG.Presents (via M)) (X Y Z : (diagrams M).Obj) :
    Triangle.Preserves (CSS.isComplete (diagrams M)) (multiply X Y Z)
      (direct P v X Y) (direct P v Y Z) (direct P v X Z) :=
  Triangle.descend _ (comparisonMap (Theory.model_ids M) v)
    (comparison_vertex _ v X) (comparison_vertex _ v Y) (comparison_vertex _ v Z)
    (atObjects_equivalence _ v X Z) (relative_triangle P v X Y).choose_spec.2.2
    (relative_triangle P v Y Z).choose_spec.2.2 (relative_triangle P v X Z).choose_spec.2.2
    (realizes_mul X Y Z)

end
end WeakUnits.Rezk.Kan.Enriched
