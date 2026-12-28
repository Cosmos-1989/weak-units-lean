module
public import WeakUnits.UniversalRealization

@[expose] public section

/-! # Vertex-level uniqueness for globe labels induced by the positive nerve -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
open WeakUnits.Cells WeakUnits.Cells.Native
open Outer (CompleteSegal)
open Realization (Pointwise Presents insert)
open Realization.Lambda (link)
open FourNerve (nerve real j₁ j₂ j₃ j₄)
open Collapse.Wreath
variable {U : Four.{0}} {X : Pre (theta 4)}

/-- The five maps are the values of a *single* labelling of the
positive nerve. The equalities include the actual vertices before
passing to the path-component quotients. -/
def Induced (q : Mor (nerve U) (restrict (site 4) X)) (l : GlobeLabels U X) : Prop :=
  (∀ x : U.O, l.l₀ .unit x =
    (q.val (theta 4).pt).app (String.point (FourNerve.first U) (a := PUnit.unit) x)) ∧
  (∀ b y, (l.l₁ b y).val =
    (q.val ((Disks.globes 4).upper (0 : Fin 4))).app (j₁ U y)) ∧
  (∀ b y, (l.l₂ b y).val.val =
    (q.val ((Disks.globes 4).upper (1 : Fin 4))).app (j₂ U y)) ∧
  (∀ b y, (l.l₃ b y).val.val.val =
    (q.val ((Disks.globes 4).upper (2 : Fin 4))).app (j₃ U y)) ∧
  ∀ b y, (l.l₄ b y).val.val.val.val =
    (q.val ((Disks.globes 4).upper (3 : Fin 4))).app (j₄ U y)

namespace Induced
variable {q : Mor (nerve U) (restrict (site 4) X)}

theorem unique {l m : GlobeLabels U X} (h : Induced q l) (k : Induced q m) : l = m := by
  obtain ⟨l₀,l₁,l₂,l₃,l₄,a,b,c,d,e⟩ := l
  obtain ⟨m₀,m₁,m₂,m₃,m₄,i,j,o,p,r⟩ := m
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨k₀,k₁,k₂,k₃,k₄⟩ := k
  have e₀ : l₀ = m₀ := by
    funext z x
    cases z
    exact (h₀ x).trans (k₀ x).symm
  subst m₀
  have e₁ : l₁ = m₁ := by
    funext z x
    apply Subtype.ext
    exact (h₁ z x).trans (k₁ z x).symm
  subst m₁
  have e₂ : l₂ = m₂ := by
    funext z x
    apply Subtype.ext
    apply Subtype.ext
    exact (h₂ z x).trans (k₂ z x).symm
  subst m₂
  have e₃ : l₃ = m₃ := by
    funext z x
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact (h₃ z x).trans (k₃ z x).symm
  subst m₃
  have e₄ : l₄ = m₄ := by
    funext z x
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact (h₄ z x).trans (k₄ z x).symm
  subst m₄
  rfl

end Induced

end
end WeakUnits.Theta.Direct
