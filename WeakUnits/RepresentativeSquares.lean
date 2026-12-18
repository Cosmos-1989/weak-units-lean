module
public import WeakUnits.RepresentativeMap

@[expose] public section

/-! # Naturality of the four hom-fibre comparisons under maps of labelled representatives -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)

open Theta.Disks (globes)
open Outer (CompleteSegal)
open Family.Mark (ValueTest step_display represents)
variable (c : Outer.Rezk X)

open Model (Level Data Valid MapOver)
open Family.Mark (fibres value_tip homSection_eq)

open Outer.DK (onHomAt)
open Outer.Transport (underMap)
variable {Y : Pre (theta 4)} (V : Representative Y)
    (F : Transform X Y) (g : StrictMap U.model V.model)

namespace Above
variable {U V F g} (m : U.Above V F g) (d : Outer.Rezk Y)
open Model.Level (Commutes)

open Wreath (susp)

def over : MapOver (U.levels c) (V.levels d) g where
  base _ := F
  one := m.first
  two := m.second
  three := m.third
  four := m.fourth
  holds₀ _ := m.points
  holds₁ := m.holds₁
  holds₂ := m.holds₂
  holds₃ := m.holds₃
  square₁ e x _ t :=
    (congrArg (F.val (susp x)).app (homSection_eq U.display₀ (U.targetComplete c).family e x t)).trans
      (homSection_eq V.display₀ (V.targetComplete d).family _ x ((m.first e).val x |>.app t)).symm
  square₂ e x _ t := by
    apply Subtype.ext
    exact (congrArg (F.val (susp (susp x))).app
      (homSection_eq U.display₁ (U.targetComplete c).family.next e x t)).trans
      (homSection_eq V.display₁ (V.targetComplete d).family.next _ x ((m.second e).val x |>.app t)).symm
  square₃ e x _ t := by
    apply Subtype.ext
    exact (congrArg (F.val (susp (susp (susp x)))).app
      (homSection_eq U.display₂ (U.targetComplete c).family.next.next e x t)).trans
      (homSection_eq V.display₂ (V.targetComplete d).family.next.next _ x ((m.third e).val x |>.app t)).symm
  square₄ e x _ t := by
    apply Subtype.ext
    exact (congrArg (F.val (susp (susp (susp (susp x))))).app
      (homSection_eq U.display₃ (U.targetComplete c).family.next.next.next e x t)).trans
      (homSection_eq V.display₃ (V.targetComplete d).family.next.next.next _ x ((m.fourth e).val x |>.app t)).symm
  cells a x := (Outer.Action.rel_iff (V.reg₃ d).arrows).mp (m.cells a x)

include c d m

theorem criterion : Realization.Pointwise F ↔ StrictMap.Weak g :=
  (over c m d).criterion (U.valid_levels c) (V.valid_levels d)

theorem local_iff : Realization.Local F ↔ StrictMap.Weak g :=
  ((over c m d).weak_iff_local (U.valid_levels c) (V.valid_levels d)).symm
end Above
end
end Representative
end WeakUnits.Rewriting.Construction
