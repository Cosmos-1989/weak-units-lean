module
public import Geometry.GridModelTheorem

@[expose] public section

/-! # The same discrete completion is a fibrant replacement in both localizations -/
namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta.Positive.Rect (product)
open Sites (Presented)
noncomputable section
variable {n : ℕ} {F G H : Diagrams n} (P : Presented (product n))
namespace Models
open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open ObjectProperty (homMk)
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented
open Sites.Presented (topTheta)

abbrev input (X : (tamsamani n).Obj) := (j n).obj X.obj

def TrivialUnit (Q : Presented (product n)) (F : Diagrams n) : Prop :=
  letI := structureOn Q
  IsFibrant ((completion n).obj F) ∧ Cofibration ((unit n).app F) ∧
    WeakEquivalence ((unit n).app F)

theorem two_replacements (X : (tamsamani n).Obj) :
    TrivialUnit (unrestricted n) (input X) ∧ TrivialUnit (truncatedGrid n) (input X) :=
  ⟨⟨(complete _).mpr (discrete_folded X), (cofibration _ _).mpr (unit_mono _),
    (equivalence _).mpr (unit_tested _)⟩,
   ⟨(truncated _).mpr (discrete_output X), (cofibration _ _).mpr (unit_mono _),
    (weak _ _).mpr (unit_weak _)⟩⟩

theorem two_tests {X Y : (tamsamani n).Obj} (f : (tamsamani n).Hom X Y) :
    ((tamsamani n).weak f ↔ (letI := structureOn (unrestricted n)
      WeakEquivalence ((j n).map f.hom))) ∧
    ((tamsamani n).weak f ↔ (letI := structureOn (truncatedGrid n)
      WeakEquivalence ((j n).map f.hom))) :=
  ⟨(discrete_test f).trans (equivalence _).symm,
   ((detects_discrete n f).symm).trans (weak _ _).symm⟩

end Models
end
end WeakUnits.Geometry.Multi.Global
