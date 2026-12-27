module
public import WeakUnits.CoverInner

@[expose] public section

/-! # Recursive weak units lift along a strict cellular cover -/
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

theorem rel₂ : Related (n := 1) (N := third U) (h := by decide) (D₂ U) = U.rel2 :=
  (adjacent_next (n := 0) (L := U.three) (K := last U) (j' := by decide) (h := by decide)
    (D₂ U) (c.layer₂ v).correct).trans (congrArg (Adjacent U.three 2 rfl) (c.rel₃ v))

theorem mark₁ : UnitMarking (n := 2) (N := second U) (h := by decide) (D₁ U) :=
  point_marks (n := 1) (L := U.two) (K := third U) (j' := by decide) (h := by decide)
    (F := D₁ U) (c.rel₂ v) (marks₁ U)

theorem pairs₂ : ProductMarks (D₂ U) :=
  up_products (c.mark₂ v) (c.pairs₃ v) ((point_pairs (n := 0) (L := U.three) (K := last U)
    (j' := by decide) (h := by decide) (F := D₂ U) (c.rel₃ v)).mpr (c.coherent v.coherent).inThree)

theorem row₁ : Admits (n := 2) (N := second U) (h := by decide) (D₁ U) :=
  admits (n := 2) (h := by decide) (m := onSecond f) (U := D₁ U) (U' := D₁ V)
    (keeps₂ c.unital) (c.equiv₂ v)
    (c.layer₂ v).products v.quasi.level₂.products
    (high_marks (c.pairs₂ v)) (ChangeRows.vertices (onThird f) (by decide) c.two) v.row₁

theorem layer₁ : LayerTest (n := 2) (N := second U) (h := by decide)
    (D₁ U) (c.layer₂ v).products :=
  (c.row₁ v).layer (c.layer₂ v).products (c.mark₁ v)

theorem equiv₁ : EquivAll (keeps₁ c.unital) :=
  equiv (n := 2) (h := by decide) (m := onSecond f) (U := D₁ U) (U' := D₁ V)
    (keeps₁ c.unital) c.one (c.layer₁ v).correct v.comparisons.hom₂
    (c.equiv₂ v)

theorem pairs₁ : ProductMarks (D₁ U) :=
  up_products (c.mark₁ v) (c.pairs₂ v) ((point_pairs (n := 1) (L := U.two) (K := third U)
    (j' := by decide) (h := by decide) (F := D₁ U) (c.rel₂ v)).mpr (c.coherent v.coherent).inTwo)

theorem row₀ : Admits (n := 3) (N := first U) (h := by decide) (D₀ U) :=
  admits (n := 3) (h := by decide) (m := onFirst f) (U := D₀ U) (U' := D₀ V)
    (keeps₁ c.unital) (c.equiv₁ v)
    (c.layer₁ v).products v.quasi.level₁.products
    (high_marks (c.pairs₁ v)) (ChangeRows.vertices (onSecond f) (by decide) c.one) v.row₀

/-- No hom comparison for the domain is assumed. The equivalences on
    the realized homs are obtained in turn from the deeper layers. -/
theorem recursive : Recursive U :=
  ⟨c.row₃ v,c.row₂ v,c.row₁ v,c.row₀ v⟩

theorem dk : Recursive.DK c.unital :=
  ((c.recursive v).weak_iff v c.unital).mp (c.weak v.coherent)

theorem preserves : Recursive.PreservesUnits (c.recursive v) v f :=
  ((c.recursive v).maps_iff v f).mpr c.unital

theorem pointwise : Positive.Realization.Pointwise (action c.unital) :=
  ((c.recursive v).dk v c.unital).mpr (c.dk v)

end CoversAll

end
end WeakUnits.Theta.Indexed
