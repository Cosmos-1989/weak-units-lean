module
public import Geometry.DiagramResolution
public import Geometry.ResolutionUniversalArrow
public import Geometry.FullImageFibres
public import Geometry.QuasiLocalizationCriterion

@[expose] public section

/-! # Simplicial localization and the universal diagram comparison -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {W : X _⦋1⦌ → Prop} {i : X ⟶ Y}
open SimplicialHo
open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)
open Joyal.Marked (IsLocalization Inverts)
/-- In particular the localization test is fully faithful on diagrams of
every shape, before passing to their homotopy categories. -/
theorem embeddings (l : IsLocalization W i) (T : SSet.{1}) [T.Quasicategory] :
    Rectangular.FullyFaithfulDiagrams ((pre i).app T) := by
  have := l.target
  have := diagrams_quasi Y T
  have := Marked.quasi W T
  rw [← Marked.restrict_inclusion l.arrows]
  exact (Rectangular.FullyFaithfulDiagrams.of_equivalence (l.universal T)).comp
    (Rectangular.FullyFaithfulDiagrams.inclusion (Marked.selected W T))

theorem full_pull (l : IsLocalization W i) (T : SSet.{1}) [T.Quasicategory] :
    (pull i T).Full ∧ (pull i T).Faithful := by
  have := diagrams_quasi Y T
  have := diagrams_quasi X T
  exact Rectangular.FullyFaithful.on_ho (f := (pre i).app T) (embeddings l T).functor

namespace Resolution
variable (r : Resolution X)

/-- All end components are among the chosen weak equivalences. -/
def MarkedUnit (W : X _⦋1⦌ → Prop) := ∀ x, W (atPoint r.unit x)

theorem on_image [T.Quasicategory] (w : r.MarkedUnit W) (a : Inverts W i)
    (b : (diagrams Y T).HomotopyCategory) :
    IsIso ((r.action T).app ((pull i T).obj b)) := by
  obtain ⟨g,rfl⟩ := (objectOfMap Y T).surjective b
  change IsIso ((r.action T).app ((mapHomotopyCategory ((pre i).app T)).obj (named g)))
  rw [named_pre]
  exact r.fixed _ (fun x => a.post g _ (w x))

/-- Factorization is tested in the homotopy category of the entire diagram
quasicategory. In particular this compares coherent transformation classes. -/
theorem universal [T.Quasicategory] (w : r.MarkedUnit W) (l : IsLocalization W i)
    {a : (diagrams X T).HomotopyCategory} {b : (diagrams Y T).HomotopyCategory}
    (α : a ⟶ (pull i T).obj b) (h : IsIso ((pull r.op T).map α))
    (c : (diagrams Y T).HomotopyCategory) :
    Function.Bijective (fun p : b ⟶ c => α ≫ (pull i T).map p) := by
  obtain ⟨_,_⟩ := full_pull l T
  exact KanDerivation.universal (r.action T) (pull i T) (r.on_image w l.arrows) α h c
end Resolution

end
end WeakUnits.Geometry.Joyal.Flow
