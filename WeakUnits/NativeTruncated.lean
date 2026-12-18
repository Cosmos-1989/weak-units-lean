module
public import WeakUnits.NativeRim

@[expose] public section

/-! # Zero-truncated four-cell spaces of the realization -/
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

namespace HomComparison
variable (cmp : HomComparison U)
include cmp

theorem truncated₃ (b) : (topRim 0).ZeroFibres (Realization.realize (D₃ U b)) :=
  Labels.first_truncated (N := last U) (h := by decide)
    (D := D₃ U) cmp.hom₄ b

theorem truncated₂ (b) : (topRim 1).ZeroFibres (Realization.realize (D₂ U b)) :=
  Labels.upper_truncated (n := 0) (N := third U) (h := by decide)
    (D := D₂ U) cmp.hom₃ cmp.truncated₃ b

theorem truncated₁ (b) : (topRim 2).ZeroFibres (Realization.realize (D₁ U b)) :=
  Labels.upper_truncated (n := 1) (N := second U) (h := by decide)
    (D := D₁ U) cmp.hom₂ cmp.truncated₂ b

theorem truncated₀ (b) : (topRim 3).ZeroFibres (Realization.realize (D₀ U b)) :=
  Labels.upper_truncated (n := 2) (N := first U) (h := by decide)
    (D := D₀ U) cmp.hom₁ cmp.truncated₁ b

theorem truncated : (topRim 3).ZeroFibres (real U) := cmp.truncated₀ PUnit.unit

end HomComparison

end FourNerve
end Native
end
end WeakUnits.Cells
