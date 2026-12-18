module
public import WeakUnits.TranslationTest

@[expose] public section

/-! # The recursive source category without an assumed realization comparison -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace FourNerve
variable {U V L : Four.{0}} (u : StrictMap U V) (v : StrictMap V L)

open Labels (FamilyOf down Correct Related)
open Labels.Arrays (LayerTest)
open Rect.Prolong.Tables (ProductCompatible)

open Native.String (point bead readBead peel)
open Labels.Arrays (UnitMarking IsIdentity Closed)
open Labels (atoms ClassOf)
open Disks (globes)

open Labels.Arrays (Admits WeakAt point_marks point_acts)

/-- The hom diagrams must admit composition respecting lower units and weak
units for the two realized translations. There is no specified unit, hom
comparison or product hypothesis. -/
structure Recursive (U : Four.{0}) : Prop where
  row₃ : Admits (n := 0) (N := last U) (h := by decide) (D₃ U)
  row₂ : Admits (n := 1) (N := third U) (h := by decide) (D₂ U)
  row₁ : Admits (n := 2) (N := second U) (h := by decide) (D₁ U)
  row₀ : Admits (n := 3) (N := first U) (h := by decide) (D₀ U)

namespace Recursive
variable (r : Recursive U)
include r

theorem quasi : QuasiUnital U := by
  have g₃ := r.row₃.layer (basis (D₄ U)) (HomComparison.mark₃ U)
  have e₃ := Labels.adjacent_last (L := U.four) (h := by decide) (D₃ U) g₃.correct
  have v₃ : Related (n := 0) (N := last U) (h := by decide) (D₃ U) = U.rel3 := e₃
  have m₂ := point_marks (n := 0) (L := U.three) (K := last U) (j' := by decide) (h := by decide)
    (F := D₂ U) v₃ (marks₂ U)
  have g₂ := r.row₂.layer g₃.products m₂
  have e₂ := Labels.adjacent_next (L := U.three) (n := 0) (K := last U) (j' := by decide)
    (h := by decide) (D₂ U) g₂.correct
  have v₂ : Related (n := 1) (N := third U) (h := by decide) (D₂ U) = U.rel2 :=
    e₂.trans (congrArg (Adjacent U.three 2 rfl) v₃)
  have m₁ := point_marks (n := 1) (L := U.two) (K := third U) (j' := by decide) (h := by decide)
    (F := D₁ U) v₂ (marks₁ U)
  have g₁ := r.row₁.layer g₂.products m₁
  have e₁ := Labels.adjacent_next (L := U.two) (n := 1) (K := third U) (j' := by decide)
    (h := by decide) (D₁ U) g₁.correct
  have v₁ : Related (n := 2) (N := second U) (h := by decide) (D₁ U) = U.rel1 :=
    e₁.trans (congrArg (Adjacent U.two 1 rfl) v₂)
  have m₀ := point_marks (n := 2) (L := U.one) (K := second U) (j' := by decide) (h := by decide)
    (F := D₀ U) v₁ (marks₀ U)
  have g₀ := r.row₀.layer g₁.products m₀
  exact ⟨g₃,g₂,g₁,g₀⟩

theorem comparisons : HomComparison U := r.quasi.comparisons
theorem coherent : Coherent U := r.quasi.coherent
theorem products : ProductCompatible (D₀ U) := r.quasi.products
theorem truncated : (topRim 3).ZeroFibres (real U) := r.quasi.truncated

theorem criterion {u : StrictMap U V} (e : StrictMap.Unital u) (s : Recursive V) :
    Realization.Pointwise (action e) ↔ StrictMap.Weak u :=
  detects e r.comparisons s.comparisons r.coherent s.coherent

end Recursive

theorem recursive_iff (U : Four.{0}) :
    Recursive U ↔ Coherent U ∧ HomComparison U :=
  ⟨fun r => ⟨r.coherent,r.comparisons⟩,fun p =>
    let k := (recursive_criterion U).mpr p
    ⟨k.level₃.admits,k.level₂.admits,k.level₁.admits,k.level₀.admits⟩⟩

end FourNerve
end Native
end
end WeakUnits.Cells
