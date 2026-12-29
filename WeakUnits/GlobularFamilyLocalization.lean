module
public import WeakUnits.GlobularFamilies

@[expose] public section

/-! # Natural inverse zigzags for globular presheaves and based families before imposing Segal maps -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

def improve (C : Cat) : RelFun (reduced C) (reduced C) where
  obj X := ⟨Resolve.obj X.val,Resolve.reduced X.property.zero (Site.object_kan X.property.fibrant)⟩
  map f := Resolve.map f
  one _ := (Resolve.Q C).map_id _
  mul _ _ := (Resolve.Q C).map_seq _ _
  weak _ h := Resolve.preserves h

def improveUnit (C : Cat) : Change (.identity _) (improve C) where
  val X := Resolve.unit X.val
  weak X := (Resolve.Q C).on_model X.property.fibrant
  natural f := ((Resolve.Q C).natural f).symm

def improvedForget (C : Cat) :
    Change ((split C).follow (realize C)) (improve C) where
  val X := Resolve.map (Split.forget X.val)
  weak X := Resolve.preserves (Split.pointwise X.property.fibrant X.property.zero)
  natural {X Y} f :=
    ((Resolve.Q C).map_seq (Split.map f) (Split.forget Y.val)).symm.trans
      ((Resolve.Q C).map_seq (Split.forget X.val) f)

theorem globular_comparison (C : Cat) : Global (split C) (realize C) where
  detects := split_test C
  reflects := realize_test C
  unit := .join (.step (improveUnit C)) (.rev (.step (improvedForget C)))
  counit := .join (.step (normalizeComparison C))
    (.rev ((Zigzag.step (collapseComparison C)).post (split C)))

theorem based_laws (C : Cat) : Rezk.WeakLaws (basedFamilies C) :=
  Coreflection.full_laws _ _ (Family.laws (tuples C) laws)

theorem based_ids (C : Cat) : Rezk.Kan.MG.Ids (basedFamilies C) :=
  Global.full_ids _ (Family.ids (tuples C) ids)

theorem globular_localization (C : Cat) : LocalizedInverses (split C) (realize C) :=
  (globular_comparison C).diagrams.localize_both
    (Theory.model_laws _) (based_laws C) (Theory.model_ids _) (based_ids C)

theorem globular_on_diagrams (C : Cat) (I : Relative.{0,0}) :
    LocalizedInverses (Ordinary.Diagrams.post I (split C))
      (Ordinary.Diagrams.post I (realize C)) :=
  Ordinary.Diagrams.localized I (globular_comparison C).diagrams
    (Theory.model_laws _) (based_laws C) (Theory.model_ids _) (based_ids C)

end
end WeakUnits.Theta.Positive.Rect.Algebra
