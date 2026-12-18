module
public import WeakUnits.NativeTruncation

@[expose] public section

/-! # The four canonical hom comparisons and the component relations they induce -/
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

open Labels (FamilyOf down Correct Related EquivAll)
open Realization (Pointwise)

def D₀ (U : Four.{0}) : FamilyOf (all U) := fun _ => marks U
def D₁ (U : Four.{0}) : FamilyOf (first U) :=
  down (n := 3) (N := first U) (h := by decide) (D₀ U)
def D₂ (U : Four.{0}) : FamilyOf (second U) :=
  down (n := 2) (N := second U) (h := by decide) (D₁ U)
def D₃ (U : Four.{0}) : FamilyOf (third U) :=
  down (n := 1) (N := third U) (h := by decide) (D₂ U)
def D₄ (U : Four.{0}) : FamilyOf (last U) :=
  down (n := 0) (N := last U) (h := by decide) (D₃ U)

/-- Full faithfulness of the four maps from realized hom diagrams to
the hom objects of realized diagrams, over all designated boundaries. -/
structure HomComparison (U : Four.{0}) : Prop where
  hom₁ : Correct (n := 3) (N := first U) (h := by decide) (D₀ U)
  hom₂ : Correct (n := 2) (N := second U) (h := by decide) (D₁ U)
  hom₃ : Correct (n := 1) (N := third U) (h := by decide) (D₂ U)
  hom₄ : Correct (n := 0) (N := last U) (h := by decide) (D₃ U)

namespace HomComparison
variable (k : HomComparison U)
include k

theorem rel₃ : Related (n := 0) (N := last U) (h := by decide) (D₃ U) =
    U.rel3 := by
  have e := Labels.adjacent_last (L := U.four)
    (h := by decide) (D₃ U) k.hom₄
  exact e

theorem rel₂ : Related (n := 1) (N := third U) (h := by decide) (D₂ U) =
    U.rel2 := by
  have e := Labels.adjacent_next (L := U.three) (n := 0) (K := last U) (j' := by decide)
    (h := by decide) (D₂ U) k.hom₃
  exact e.trans (congrArg (Adjacent U.three 2 rfl) k.rel₃)

theorem rel₁ : Related (n := 2) (N := second U) (h := by decide) (D₁ U) =
    U.rel1 := by
  have e := Labels.adjacent_next (L := U.two) (n := 1) (K := third U) (j' := by decide)
    (h := by decide) (D₁ U) k.hom₂
  exact e.trans (congrArg (Adjacent U.two 1 rfl) k.rel₂)

theorem rel₀ : Related (n := 3) (N := first U) (h := by decide) (D₀ U) =
    (fun _ => StrictMap.rel0 U) := by
  have e := Labels.adjacent_next (L := U.one) (n := 2) (K := second U) (j' := by decide)
    (h := by decide) (D₀ U) k.hom₁
  exact e.trans (congrArg (Adjacent U.one 0 rfl) k.rel₁)

end HomComparison

end FourNerve
end Native
end
end WeakUnits.Cells
