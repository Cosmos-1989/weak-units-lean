module
public import WeakUnits.AlgebraCompletenessComparison

@[expose] public section

/-! # Complete categorical algebras and complete category objects after localization -/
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

open Pasting (WeakMap KanTest Sub)
open Prolong.Full (axis identityAt side AxisComplete axis_transport axis_natural)
namespace CompleteComparison
open Coreflection (full full_laws)

variable (P : Inner C) {Q : Pre (delta C) → Prop}
  (d : ∀ X, Q X ↔ CategoryObject P X ∧ AxisComplete X)

def identify : RelFun (Multi.diagrams Q) (categoryPart P) where
  obj X := ⟨⟨X.val,((d X.val).mp X.property).1⟩,((d X.val).mp X.property).2⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

def unidentify : RelFun (categoryPart P) (Multi.diagrams Q) where
  obj X := ⟨X.val.val,(d _).mpr ⟨X.val.property,X.property⟩⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

def label := (identify P d).follow (extract P)
def assemble := (build P).follow (unidentify P d)

theorem compare : Global (label P d) (assemble P d) :=
  (show Global (identify P d) (unidentify P d) from Global.by_identity rfl rfl).thenPair
    (comparison P)

theorem equivalence : LocalizedInverses (label P d) (assemble P d) :=
  (compare P d).diagrams.localize_both (Theory.model_laws _) (laws P)
    (Theory.model_ids _) (ids P)

theorem on_diagrams (I : Relative.{0,0}) :
    LocalizedInverses (Ordinary.Diagrams.post I (label P d))
      (Ordinary.Diagrams.post I (assemble P d)) :=
  Ordinary.Diagrams.localized I (compare P d).diagrams (Theory.model_laws _) (laws P)
    (Theory.model_ids _) (ids P)

end CompleteComparison
end
end WeakUnits.Theta.Positive.Rect.Algebra
