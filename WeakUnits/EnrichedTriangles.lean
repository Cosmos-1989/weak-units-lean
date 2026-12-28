module
public import WeakUnits.TwoStepChain
public import WeakUnits.PreservesSegalComposition
public import WeakUnits.DerivedAssociator

@[expose] public section

/-! # The composable pairs of the simplicial enrichment give actual fixed triangles -/

namespace WeakUnits.Rezk.Kan.Enriched
open Tamsamani Transfer
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {X Y Z : (diagrams M).Obj}
open MG

abbrev inputs (X Y Z : (diagrams M).Obj) :=
  prod (Reflection.maps X.val Y.val) (Reflection.maps Y.val Z.val)

abbrev multiply (X Y Z : (diagrams M).Obj) := Reflection.multiply X.val Y.val Z.val

def triangle (X Y Z : (diagrams M).Obj) :
    Hom (inputs X Y Z) (Triangle.diagram (vertex X) (vertex Y) (vertex Z)) where
  app {_ k} v := ⟨Triangle.chain (C := atDegree M k) (a := X) (b := Y) (c := Z) v.1 v.2,by
    intro i
    rcases Triangle.three i with rfl|rfl|rfl <;> rfl⟩
  nat {_ _ k l} _ s v := by
    let u := Triangle.chain (C := atDegree M l) (a := X) (b := Y) (c := Z) v.1 v.2
    exact Subtype.ext (Triangle.rebuild (C := atDegree M k)
      ((MG.onOrdinary (operator M s)).app (p := (2,())) (k := 0) u))

theorem triangle_sides (X Y Z : (diagrams M).Obj) :
    (triangle X Y Z).comp (Triangle.spine (vertex X) (vertex Y) (vertex Z)) =
      prodMap (arrow X Y) (arrow Y Z) := by
  apply Hom.ext
  intro p k v
  let u := ((triangle X Y Z).comp (Triangle.spine (vertex X) (vertex Y) (vertex Z))).app v
  exact Prod.ext (Subtype.ext (MG.recover (A := atDegree M k) u.1.val).symm)
    (Subtype.ext (MG.recover (A := atDegree M k) u.2.val).symm)

theorem triangle_long (X Y Z : (diagrams M).Obj) :
    (triangle X Y Z).comp (Triangle.long (vertex X) (vertex Y) (vertex Z)) =
      (multiply X Y Z).comp (arrow X Z) := by
  apply Hom.ext
  intro p k v
  let u := ((triangle X Y Z).comp (Triangle.long (vertex X) (vertex Y) (vertex Z))).app v
  exact Subtype.ext (MG.recover (A := atDegree M k) u.val).symm

end
end WeakUnits.Rezk.Kan.Enriched
