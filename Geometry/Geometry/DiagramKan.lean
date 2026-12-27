module
public import Geometry.DiagramMapping
public import Geometry.FibrationComparison
public import WeakUnits.HorizontalLifts
public import WeakUnits.LargeFibrantPowers
public import WeakUnits.SegalPresentation

@[expose] public section

/-! # Kan complexes of rows and mapping spaces for complete Segal targets -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

variable {A B C : Diagram.{u}}

open MonoidalCategory
open Rezk.Kan (prod vert prodMap)
variable {K L : SSet.{u}}

open Rezk.Kan (MapSpace enclose unpack enclose_unpack unpack_enclose)

open Rezk.Kan (Fibrant Trivial)

private theorem same {P : Shape 1 → ℕ → Type u}
    {r s : ∀ {p q : Shape 1} {k l}, Op p q → Delta k l → P q l → P p k}
    {a b c d} (h : @r = @s) :
    (⟨P,@r,a,b⟩ : Space 1) = ⟨P,@s,c,d⟩ := by
  cases h
  rfl

theorem read_write (X : Space.{u} 1) : read (write X) = X := by
  apply same
  exact funext fun p => funext fun q => funext fun k => funext fun l =>
    funext fun a => funext fun t => funext fun x => joint (X := X) a t x

def Complete (A : Diagram.{1}) := Rezk.Kan.CSS.Complete (read A)

@[simp] theorem complete_iff (X : Space.{1} 1) : Complete (write X) ↔ Rezk.Kan.CSS.Complete X := by
  rw [Complete,read_write]

open SSet HomotopicalAlgebra SSet.modelCategoryQuillen
variable {D E : Diagram.{1}}

theorem Complete.map_kan (d : Complete D) (E : Diagram.{1}) : KanComplex (Mapping E D) :=
  Large.kan (d.fibrant.mapSpace _)

theorem Complete.row_kan (d : Complete D) (a : SimplexCategoryᵒᵖ) : KanComplex (D.obj a) := by
  let e := (counit D).app a
  have h : KanComplex ((write (read D)).obj a) :=
    Large.kan (Rezk.Kan.Rows.fibre d.fibrant a.unop.len)
  refine (isFibrant_iff _).mpr ?_
  rw [show Limits.terminal.from (D.obj a) =
    e.inv ≫ Limits.terminal.from ((write (read D)).obj a) by subsingleton]
  infer_instance

def fibrationTests (X : Space.{0} 1) (U : Transfer.Part X) (D : Diagram.{1}) :=
  (MorphismProperty.monomorphisms SSet.{1}).rlp
    (Large.induced (Rezk.Kan.restrict (Rezk.Kan.incl U) (read D)))

/-- Spine and walking-isomorphism mapping tests are expressed by the
right lifting class of all monos of Mathlib simplicial sets. -/
theorem tests (D : Diagram.{1}) :
    Complete D ↔ Fibrant (read D) ∧
      (∀ k, fibrationTests _ (Rezk.Kan.CSS.spine k) D) ∧
        fibrationTests _ Rezk.Kan.CSS.origin D := by
  simp only [Complete,Rezk.Kan.CSS.tests,fibrationTests,Large.trivial_iff]

end
end WeakUnits.Geometry.Bisimplicial
