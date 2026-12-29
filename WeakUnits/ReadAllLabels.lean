module
public import WeakUnits.DiscreteLabelling

@[expose] public section

/-! # The five simultaneous tests through discretization -/

namespace WeakUnits.Tamsamani.Named
open Transfer Coordinates
open Recursive (inverse forth)
open Recursive.Essential (Obj Eqv eqv_map)
open Theta (Pre Transform theta)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Tuple (designate object_equiv)
open Theta.Direct.Grid.Fibres (Bridge Globes)
open Tamsamani.Fibres (Link Arrow)
open Theta.Positive.Outer (ob)
open Theta.Positive.Rect (rho)
open Cells (StrictMap)
noncomputable section

open Theta.Positive.Outer.Action (hom)
open Recursive.Essential (pair)
open Cells
open Theta.Direct (GlobeLabels Names Reads rooms)
variable {B C : Type} {d n : Nat} {S : Signature B d} {T : Signature C d}
    {A : Layer S} {D : Layer T}

variable {U : Four.{0}} {P : Pre (theta 4)} {X : Space.{0} 4}

def all (p : Stage P X) (l : Theta.Direct.GlobeLabels U P) : Labelling U X := by
  let p₀ : ∀ _ : PUnit, Stage P X := fun _ => p
  let p₁ := step (A := objects U.O) p₀ l.l₀
  let p₂ := step (A := U.one) p₁ l.l₁
  let p₃ := step (A := U.two) p₂ l.l₂
  let p₄ := step (A := U.three) p₃ l.l₃
  exact ⟨mark (A := objects U.O) p₀ l.l₀,mark p₁ l.l₁,mark p₂ l.l₂,
    mark p₃ l.l₃,mark p₄ l.l₄,recognizes p₀ l.r₀,recognizes p₁ l.r₁,recognizes p₂ l.r₂,
    recognizes p₃ l.r₃,fun b => last (p₄ b) _ (l.r₄ b)⟩

theorem top_bijective (p : Stage P X) (l : Theta.Direct.GlobeLabels U P) (b : U.three.Ends) :
    Function.Injective ((all p l).t₄ b) ∧ Function.Surjective ((all p l).t₄ b) :=
  (all p l).h₄ b

end
end WeakUnits.Tamsamani.Named
