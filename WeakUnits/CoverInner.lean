module
public import WeakUnits.CoverIdentityActions
public import WeakUnits.ReflectLayer

@[expose] public section

/-! # Recursive comparison on the two deepest hom systems -/
namespace WeakUnits.Theta.Indexed
open Cells Cells.Native Cells.Native.FourNerve
noncomputable section
variable {U V W : Four.{0}} {f : StrictMap U V}

namespace CoversAll
variable (c : CoversAll f)
open Labels Labels.Arrays
open ChangeRows (equiv admits)
variable (v : Recursive V)
include c v

theorem row₃ : Admits (n := 0) (N := last U) (h := by decide) (D₃ U) :=
  admits (n := 0) (h := by decide) (m := onLast f) (U := D₃ U) (U' := D₃ V)
    (keeps₄ c.unital) ((criterion₄ c.unital).mpr c.four)
    (basis (D₄ U)) (basis (D₄ V))
    (high_marks (empty_products (D₄ U))) (fun w => (c.four w).2) v.row₃

theorem layer₃ : LayerTest (n := 0) (N := last U) (h := by decide)
    (D₃ U) (basis (D₄ U)) :=
  (c.row₃ v).layer (basis (D₄ U)) (HomComparison.mark₃ U)

theorem equiv₃ : EquivAll (keeps₃ c.unital) :=
  equiv (n := 0) (h := by decide) (m := onLast f) (U := D₃ U) (U' := D₃ V)
    (keeps₃ c.unital) c.three (c.layer₃ v).correct v.comparisons.hom₄
    ((criterion₄ c.unital).mpr c.four)

theorem rel₃ : Related (n := 0) (N := last U) (h := by decide) (D₃ U) = U.rel3 :=
  adjacent_last (L := U.four) (h := by decide) (D₃ U) (c.layer₃ v).correct

theorem mark₂ : UnitMarking (n := 1) (N := third U) (h := by decide) (D₂ U) :=
  point_marks (n := 0) (L := U.three) (K := last U) (j' := by decide) (h := by decide)
    (F := D₂ U) (c.rel₃ v) (marks₂ U)

theorem pairs₃ : ProductMarks (D₃ U) :=
  up_products (HomComparison.mark₃ U) (empty_products (D₄ U))
    ((HomComparison.pair₃ U).mpr (c.coherent v.coherent).inFour)

theorem row₂ : Admits (n := 1) (N := third U) (h := by decide) (D₂ U) :=
  admits (n := 1) (h := by decide) (m := onThird f) (U := D₂ U) (U' := D₂ V)
    (keeps₃ c.unital) (c.equiv₃ v)
    (c.layer₃ v).products v.quasi.level₃.products
    (high_marks (c.pairs₃ v)) (ChangeRows.vertices (onLast f) (by decide) c.three) v.row₂

theorem layer₂ : LayerTest (n := 1) (N := third U) (h := by decide)
    (D₂ U) (c.layer₃ v).products :=
  (c.row₂ v).layer (c.layer₃ v).products (c.mark₂ v)

theorem equiv₂ : EquivAll (keeps₂ c.unital) :=
  equiv (n := 1) (h := by decide) (m := onThird f) (U := D₂ U) (U' := D₂ V)
    (keeps₂ c.unital) c.two (c.layer₂ v).correct v.comparisons.hom₃
    (c.equiv₃ v)

end CoversAll

end
end WeakUnits.Theta.Indexed
