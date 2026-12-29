module
public import Geometry.StrictComputadCharts

@[expose] public section

/-! # The initial globe and the proper subdivision theorem for genuine strict functors -/
namespace WeakUnits.Geometry.Subdivision.StrictComputad
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Universal
noncomputable section
variable (P : Globes.Internal.Computad) (r : P.Arrow)

/-- This definition uses the least-dimensional globe, even when the
principal arrow is represented by an iterated identity in dimension three. -/
def globe : All P r := (coordinate P r).inverse.obj ⟨Fibre.principalGlobe _ _⟩

def initial : Limits.IsInitial (globe P r) := by
  refine Limits.IsInitial.ofUniqueHom (fun p => ?_) (fun _ _ => thin P r _ _)
  have h : (Fibre.principalGlobe P.nerve (sectionOf P r)).Refines
      ((coordinate P r).functor.obj p).data :=
    Fibre.first_globe P.effective _
  exact (coordinate P r).inverse.map (X := ⟨Fibre.principalGlobe _ _⟩)
    (Y := (coordinate P r).functor.obj p) ⟨h.choose,h.choose_spec⟩

theorem deleted (p : All P r) :
    StrictChart.proper (description 3) (A := P.T) r p ↔ p ≠ globe P r := by
  apply not_congr
  refine (Fibre.globe_unique ((coordinate P r).functor.obj p).data).trans ⟨?_,?_⟩
  · exact fun h => congrArg (coordinate P r).inverse.obj (congrArg Labelled.mk h)
  · exact fun h => congrArg (fun t => ((coordinate P r).functor.obj t).data) h

theorem arrow_dimension (p : All P r) :
    (description 3).HasDimension r (Dimension.heightOf 3 p.shape) :=
  StrictChart.height P.effective p

theorem admits :
    Nonempty (Proper P r) ↔
      ¬ (description 3).HasDimension r 0 ∧ ¬ P.Generator r := by
  rw [← P.positive_nongenerator,← Four.admits]
  exact ⟨Nonempty.map (ambientProper P r).functor.obj,Nonempty.map (ambientProper P r).inverse.obj⟩

theorem empty :
    IsEmpty (Proper P r) ↔ (description 3).HasDimension r 0 ∨ P.Generator r := by
  rw [← not_nonempty_iff,admits,← not_or,not_not]

/-- The ordinary categorical nerve is realized by Mathlib's simplicial
set realization. The input is an arbitrary arrow of the final category. -/
theorem proposition_4_3 (pos : ¬ (description 3).HasDimension r 0) (ng : ¬ P.Generator r) :
    ContractibleSpace (classifying (Proper P r)) := by
  let h := Four.proposition_4_3 P.partitions (P.enter r)
    ((P.positive_nongenerator r).mpr ⟨pos,ng⟩)
  exact (classifyingIso (ambientProper P r)).contractibleSpace

end
end WeakUnits.Geometry.Subdivision.StrictComputad
