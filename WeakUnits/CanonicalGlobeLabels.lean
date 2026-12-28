module
public import WeakUnits.GlobeLabelTransfer

@[expose] public section

/-! # The five simultaneous component tests on the marked realization -/

namespace WeakUnits.Theta.Direct
open Site Positive Cells.Algebraic
open Ordinary (RelFun)
noncomputable section
open WeakUnits.Cells WeakUnits.Cells.Native
open Labels (FamilyOf Correct ClassOf Related point atObj down)
open Labels.Joint (individual)
open Realization (insert realize Pointwise)
namespace GlobeLabels
open FourNerve
variable {U V : Four.{0}}

/-- Read each next cell in the hom object of the preceding labels. -/
def canonical (u : Intrinsic U) : GlobeLabels U (real U) := by
  let q₀ : ∀ b, Mor ((all U).space b) (restrict (site 4) (real U)) :=
    fun _ => insert (marks U)
  let q₁ := individual (n := 3) (h := by decide) (N := first U) q₀
  let q₂ := individual (n := 2) (h := by decide) (N := second U) q₁
  let q₃ := individual (n := 1) (h := by decide) (N := third U) q₂
  let q₄ := individual (n := 0) (h := by decide) (N := last U) q₃
  have k := u.recursive.comparisons
  have e₀ : Matched (D₀ U) q₀ :=
    fun _ => ⟨Transform.id _,fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩,rfl⟩
  have c₀ := fun _ : PUnit => is_complete U
  have c₁ := Recognition.hom_complete (n := 3) (N := first U) (h := by decide) q₀ c₀
  have c₂ := Recognition.hom_complete (n := 2) (N := second U) (h := by decide) q₁ c₁
  have c₃ := Recognition.hom_complete (n := 1) (N := third U) (h := by decide) q₂ c₂
  have e₁ : Matched (D₁ U) q₁ := descend e₀ c₀ k.hom₁
  have e₂ : Matched (D₂ U) q₂ := descend e₁ c₁ k.hom₂
  have e₃ : Matched (D₃ U) q₃ := descend e₂ c₂ k.hom₃
  have e₄ : Matched (D₄ U) q₄ := descend e₃ c₃ k.hom₄
  exact ⟨_,_,_,_,_,read_step e₀ k.rel₀,read_step e₁ k.rel₁,
    read_step e₂ k.rel₂,read_step e₃ k.rel₃,read_last e₄⟩

end GlobeLabels
end
end WeakUnits.Theta.Direct
