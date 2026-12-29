module
public import Geometry.NamedTopReduction

@[expose] public section

/-! # The same representatives classify the three presentations at all five degrees -/

namespace WeakUnits.Geometry.NamedLabels
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta (Pre theta Transform)
open Theta.Positive.Rect (product)
open Tamsamani.Named (Stage Vertex cell classify)
open Tamsamani.Recursive.Essential (Obj Classes cl cl_eq clMap)
open ComponentsOfSpace (homeomorphism at_vertex)
variable {n : ℕ} {P Q : Pre (theta n)} {X Y : Tamsamani.Space.{0} n}

open Cells
open Theta.Direct (rooms)
open Theta.Positive.Rect.Multi (Top)
open Tamsamani.Named (Labelling mark targets step)
variable {U : Four.{0}} {P : Pre (theta 4)} {X : Tamsamani.Space.{0} 4}

structure Complete (l : Theta.Direct.GlobeLabels U P) (t : Labelling U X) : Prop where
  objects : Exact (StrictMap.rel0 U) P X (l.l₀ .unit) (t.t₀ .unit)
  one : ∀ b, Exact (U.rel1 b) (rooms (n := 3) l.l₀ b) (targets t.t₀ b) (l.l₁ b) (t.t₁ b)
  two : ∀ b, Exact (U.rel2 b) (rooms (n := 2) l.l₁ b) (targets t.t₁ b) (l.l₂ b) (t.t₂ b)
  three : ∀ b, Exact (U.rel3 b) (rooms (n := 1) l.l₂ b) (targets t.t₂ b) (l.l₃ b) (t.t₃ b)
  four : ∀ b, Fixed (rooms (n := 0) l.l₃ b) (targets t.t₃ b) (l.l₄ b) (t.t₄ b)

theorem complete (p : Stage P X) (k : Top P) (l : Theta.Direct.GlobeLabels U P) :
    Complete l (Tamsamani.Named.all p l) := by
  let p₀ : ∀ _ : PUnit, Stage P X := fun _ => p
  let p₁ := step (A := objects U.O) p₀ l.l₀
  let p₂ := step (A := U.one) p₁ l.l₁
  let p₃ := step (A := U.two) p₂ l.l₂
  let p₄ := step (A := U.three) p₃ l.l₃
  have a := pass (L := objects U.O) p₀ l.l₀ (fun _ => k)
  have b := pass (L := U.one) p₁ l.l₁ a
  have c := pass (L := U.two) p₂ l.l₂ b
  have d := pass (L := U.three) p₃ l.l₃ c
  exact ⟨layer p₀ l.r₀ .unit,layer p₁ l.r₁,layer p₂ l.r₂,layer p₃ l.r₃,
    fun i => fixed (p₄ i) (d i) _ (l.r₄ i)⟩

end
end WeakUnits.Geometry.NamedLabels
