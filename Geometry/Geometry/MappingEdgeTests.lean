module
public import Geometry.SaturationOfSpaces

@[expose] public section

/-! # Detecting a strict source arrow by evaluation in the localized category of spaces -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}

open Joyal.Marked (Inverts IsLocalization ExtensionTest boxes)
open Joyal.Nerves (mark)
open Joyal.Reversal (oppositeUnit nerve_localizes nerve_test)
open MonoidalCategory
open SimplicialHo (Related diagrams)
open scoped Simplicial
variable {J : Type 1} [Category.{0} J] {V : MorphismProperty J}
    {E : J ⥤ PositiveDiagram n} {F G : Pairs n ⥤ SSet.{0}}
    {A B T : SSet.{1}} {p : nerve J ⟶ A} {j : nerve (Targets n) ⟶ B}
    {l : nerve SSet.{0} ⟶ T}
open CategoryTheory.ComposableArrows (mk₀ mk₁)
open Joyal (IsoEdge transpose)
variable {x y : J}
def testEdge (f : x ⟶ y) (t : Targets n) : (nerve Jᵒᵖ ⊗ nerve (Targets n)) _⦋1⦌ :=
  (mk₁ f.op,mk₁ (𝟙 t))

theorem on_test_edge (E : J ⥤ PositiveDiagram n) (F : Pairs n ⥤ SSet.{0})
    (f : x ⟶ y) (t : Targets n) :
    (raw E F).app (op ⦋1⦌) (testEdge f t) = mk₁ (F.map (atTarget (E.map f) t)) := by
  rw [← ComposableArrows.mk₁_hom ((raw E F).app (op ⦋1⦌) (testEdge f t))]
  rfl

theorem source_iff_edges (E : J ⥤ PositiveDiagram n)
    (d : IsLocalization (mark Small.weak) l) (f : x ⟶ y) :
    sourceWeak n (E.map f) ↔ ∀ t : Targets n, IsoEdge (X := T)
      ((raw E (mappings n) ≫ l).app (op ⦋1⦌) (testEdge f t)) := by
  rw [source_test]
  refine forall_congr' fun t => ?_
  rw [← atTarget_map]
  refine (space_edge d ((mappings n).map (atTarget (E.map f) t))).trans ?_
  exact iff_of_eq (congrArg (IsoEdge (X := T)) (congrArg (l.app (op ⦋1⦌))
    (on_test_edge E (mappings n) f t).symm))

theorem ExactSource.detects_raw (u : ExactSource E V)
    (s : Test F) (d : IsLocalization (mark Small.weak) l) (f : x ⟶ y) :
    V f ↔ ∀ t : Targets n, IsoEdge (X := T)
      ((raw E F ≫ l).app (op ⦋1⦌) (testEdge f t)) := by
  let _ := d.target
  rw [u f,source_iff_edges E d]
  exact forall_congr' fun t => Joyal.related_iff_isoEdge (s.compare_raw E d.arrows) (testEdge f t)

theorem lifted_edges (u : ExactSource E V) (s : Test F)
    (d : IsLocalization (mark Small.weak) l) {g : A.op ⊗ B ⟶ T}
    (r : Lifts E F (oppositeUnit p) j l g) (f : x ⟶ y) :
    V f ↔ ∀ t : Targets n, IsoEdge (X := T)
      (((oppositeUnit p ⊗ₘ j) ≫ g).app (op ⦋1⦌) (testEdge f t)) := by
  rw [u.detects_raw s d]
  exact forall_congr' fun t => (Joyal.related_iff_isoEdge r (testEdge f t)).symm

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
