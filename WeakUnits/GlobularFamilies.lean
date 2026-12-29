module
public import WeakUnits.ResolvedRowNaturality
public import WeakUnits.PresentedLocalization

@[expose] public section

/-! # Splitting and reassembling globular presheaves as based families -/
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

def basedFamilies (C : Cat) :=
  Coreflection.full (Bisimplex.Total.Families.families (tuples C)) Based

def reduced (C : Cat) := Multi.diagrams (Reduced (C := C))

def split (C : Cat) : RelFun (reduced C) (basedFamilies C) where
  obj X := ⟨Split.family X.property.fibrant,Split.based _⟩
  map {X Y} f := Split.send X.property.fibrant Y.property.fibrant f
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := (Split.send_iff X.property Y.property f).mpr

def realize (C : Cat) : RelFun (basedFamilies C) (reduced C) where
  obj M := ⟨Resolve.obj M.val.space,Resolve.from_based M.property⟩
  map f := Resolve.map f.val
  one _ := (Resolve.Q C).map_id _
  mul _ _ := (Resolve.Q C).map_seq _ _
  weak f w := Resolve.preserves ((tested_total f).mp w).2

def normalize (C : Cat) : RelFun (basedFamilies C) (reduced C) where
  obj M := ⟨Normalize.whole M.val,Normalize.whole_reduced M.property⟩
  map f := Resolve.map (Normalize.map f)
  one M := (congrArg (Resolve.Q C).map (Normalize.map_id M.val)).trans
    ((Resolve.Q C).map_id _)
  mul f g := (congrArg (Resolve.Q C).map (Normalize.map_comp f g)).trans
    ((Resolve.Q C).map_seq _ _)
  weak {M N} _ w := Normalize.whole_weak M.property N.property w

theorem split_test (C : Cat) : Tamsamani.DetectsWeak (split C) :=
  fun {X Y} f => Split.send_iff X.property Y.property f

theorem realize_test (C : Cat) : Tamsamani.DetectsWeak (realize C) := by
  intro M N f
  refine ⟨fun h => ?_,(realize C).weak f⟩
  apply (based_total M.property N.property f).mpr
  intro i
  apply HEquiv.cancel_right (Resolve.strong _ (total_kan N.val) i)
  exact (congrArg HEquiv (congrArg (fun t => Transform.val t i)
    ((Resolve.Q C).natural f.val))).mp
      ((Resolve.strong _ (total_kan M.val) i).comp (h i))

def collapseComparison (C : Cat) : Change (realize C) (normalize C) where
  val M := Resolve.map (Normalize.includeSpace M.val)
  weak M := Normalize.bridge M.property
  natural f := Normalize.bridge_natural f

def normalizeComparison (C : Cat) :
    Change (.identity (basedFamilies C)) ((normalize C).follow (split C)) where
  val M := Normalize.lift M.val
  weak M := Normalize.lift_weak M.property
  natural f := Normalize.lift_natural f

end
end WeakUnits.Theta.Positive.Rect.Algebra
