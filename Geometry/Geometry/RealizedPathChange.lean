module
public import Geometry.FullClosedFamilies
public import Geometry.Subdivisions

@[expose] public section

/-! # Changing height preserves the geometric space of all extensions with fixed data -/

namespace WeakUnits.Geometry
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
open RelativePaths (Result realize_solutions)
namespace FullComparison

variable {C D : Theta.Cat} {X : SetPre C} {Y : SetPre D} {V : Pre C} {R : Pre D}
    (F : Domains X V Y R) {A B : Part X}

def solutionHomeo {a b : Part Y} (u : F.part A = a) (v : F.part B = b)
    (i : Below A B) (j : Below a b)
    (e : Fin 2 → (Theta.Site.space B V).obj 0) (g : (Theta.Site.space A V).obj 1) :
    Geometry.space (Extensions (select V i) e g) ≃ₜ
      Geometry.space (Extensions (select R j) (fun k => (F.atPart B v).to.app (e k))
        ((F.atPart A u).to.app g)) :=
  homeo (PathSquare.iso (F.atPart B v) (F.atPart A u) (F.commutes u v i j)
    (fun _ => rfl) rfl)

theorem joins_continuous {i : Below A B} {g : (Theta.Site.space A V).obj 1}
    {x y : (Theta.Site.space B V).obj 0} (w : Pasting.Arc.Joins (select V i) g x y) :
    RelativePaths.ContinuousSolution (select V i) (fun j => if j = 0 then x else y) g := by
  obtain ⟨q,h,k,p⟩ := w
  refine RelativePaths.of_edge (q := q) ?_ p
  intro j
  fin_cases j
  · exact h
  · exact k

end FullComparison
end
end WeakUnits.Geometry
