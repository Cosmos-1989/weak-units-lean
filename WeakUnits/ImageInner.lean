module
public import WeakUnits.ImagesOfUnits
public import WeakUnits.TransferOnPairs
public import WeakUnits.CoverRecursive
public import WeakUnits.WeakUnitImages

@[expose] public section

/-! # Images of the two innermost levels along a cellular cover -/

namespace WeakUnits.Theta.Indexed
open Cells Cells.Native Cells.Native.FourNerve
noncomputable section
variable {U V : Four.{0}} {f : StrictMap U V}
namespace CoversAll
variable (c : CoversAll f)
open Labels Labels.Arrays
open ChangeRows (equiv admits_image)

include c

theorem joints₁ : FaceMap.LiftsJoints c.vertices.next :=
  c.vertices.joints (fun w => ⟨w,rfl⟩) (FaceMap.lifts_ident _)

theorem joints₂ : FaceMap.LiftsJoints c.p.next := c.p.joints c.wall₁ c.joints₁

theorem joints₃ : FaceMap.LiftsJoints c.q.next := c.q.joints c.wall₂ c.joints₂

variable (r : Recursive U)
include r

theorem image_four : CompatibleUnits V.four 3 rfl V.equal4 :=
  FaceMap.Cover.compatible_image 3 rfl c.r c.t c.detects₄ c.joints₃ r.coherent.inFour

theorem image_three : CompatibleUnits V.three 2 rfl V.rel3 :=
  FaceMap.Cover.compatible_image 2 rfl c.q c.r c.detects₃ c.joints₂ r.coherent.inThree

theorem image_two : CompatibleUnits V.two 1 rfl V.rel2 :=
  FaceMap.Cover.compatible_image 1 rfl c.p c.q c.detects₂ c.joints₁ r.coherent.inTwo

theorem image_row₃ : Admits (n := 0) (N := last V) (h := by decide) (D₃ V) :=
  admits_image (n := 0) (h := by decide) (m := onLast f) (U := D₃ U) (U' := D₃ V)
    (keeps₄ c.unital) ((criterion₄ c.unital).mpr c.four)
    (high_marks (empty_products (D₄ V))) c.wall₃ c.three r.row₃

theorem image_layer₃ : LayerTest (n := 0) (N := last V) (h := by decide)
    (D₃ V) (basis (D₄ V)) :=
  (c.image_row₃ r).layer (basis (D₄ V)) (HomComparison.mark₃ V)

theorem image_equiv₃ : EquivAll (keeps₃ c.unital) :=
  equiv (n := 0) (h := by decide) (m := onLast f) (U := D₃ U) (U' := D₃ V)
    (keeps₃ c.unital) c.three r.comparisons.hom₄ (c.image_layer₃ r).correct
    ((criterion₄ c.unital).mpr c.four)

theorem image_pairs₃ : ProductMarks (D₃ V) :=
  up_products (HomComparison.mark₃ V) (empty_products (D₄ V))
    ((HomComparison.pair₃ V).mpr (c.image_four r))

theorem image_row₂ : Admits (n := 1) (N := third V) (h := by decide) (D₂ V) :=
  admits_image (n := 1) (h := by decide) (m := onThird f) (U := D₂ U) (U' := D₂ V)
    (keeps₃ c.unital) (c.image_equiv₃ r)
    (high_marks (c.image_pairs₃ r)) c.wall₂ c.two r.row₂

end CoversAll
end
end WeakUnits.Theta.Indexed
