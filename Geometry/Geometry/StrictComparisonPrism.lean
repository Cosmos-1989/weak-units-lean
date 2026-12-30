module
public import Geometry.StrictPrismLegs
public import Geometry.PureFamilyHomotopies

@[expose] public section

/-! # A common strict diagram with a homotopy between the given comparisons -/
namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Labelled Sides)
open Cells Cells.Native

open Cells.Algebraic (source recDiagram)
open Categories (Base)

variable {Y : J ⥤ Pure}
open Theta.Indexed.View (height₄)
open Families (insertTime tensorDiagram along endpoint homotopy)
variable {D E G : J ⥤ Base Algebraic.source}

open Categories (weak)

variable (A : Fin 2 → J ⥤ Base Algebraic.source) (p : ∀ j, pureNerve (A j) ⟶ Y)

theorem comparison_prism (h : PositiveFibrant Y) (u : ∀ x, ObjectPresentation (Y.obj x))
    (c : ∀ j, Compares h (p j) u) :
    ∃ M : J ⥤ Base Algebraic.source, ∃ f : ∀ j, M ⟶ A j,
      (∀ j x, weak Algebraic.source ((f j).app x)) ∧
      ∃ H : tensorDiagram (pureNerve M) Δ[1] ⟶ Y,
        ∀ j, insertTime (pureNerve M) j ≫ H = pureArrow (f j) ≫ p j := by
  obtain ⟨D,q,z,l⟩ := Algebraic.labelled_span (fun j => sourceData (A j))
    h.injective (presents_each h u) (fun j => naturalLabels _ _ (p j))
    (fun j => (compares_iff h (p j) u).mp (c j))
  let M := sourceFunctor (C := Algebraic.source) D
  let f : ∀ j, M ⟶ A j := fun j => ⟨(q j).val,fun _ _ t => (q j).natural t⟩
  refine ⟨M,f,fun j => (q j).weak,Families.homotopy (T := Y) (no_auxiliary_value M) z,fun j => ?_⟩
  exact (Families.time (T := Y) (no_auxiliary_value M) z j).trans
    ((congrArg (endpoint (T := Y) (no_auxiliary_value M)) (l j)).trans
      (endpoint_pure (f j) (p j)))

end
end WeakUnits.Geometry.Sites.Diagrams
