module
public import Geometry.MappingEdgeTests

@[expose] public section

/-! # The source test is invertibility of one natural transformation on all localized targets -/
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
theorem target_test [T.Quasicategory] (b : IsLocalization (mark (targetWeak n)) j)
    (g : A ⊗ B ⟶ T) (e : A _⦋1⦌) :
    IsoEdge (X := diagrams B T) ((transpose g).app _ e) ↔
      ∀ t : Targets n, IsoEdge (X := T) (g.app _ (e,j.app (op ⦋1⦌) (mk₁ (𝟙 t)))) := by
  let h := A ◁ j ≫ g
  have k : IsoEdge (X := diagrams B T) ((transpose g).app _ e) ↔
      IsoEdge (X := diagrams (nerve (Targets n)) T) ((transpose h).app _ e) := by
    unfold h
    rw [Joyal.transpose_restrict]
    exact ⟨fun r => r.map ((MonoidalClosed.pre j).app T),Joyal.Marked.pre_reflects b _⟩
  rw [k,Joyal.pointwise]
  have v (t : Targets n) : (Joyal.evaluate T (Y := nerve (Targets n)) (nerveEquiv.symm t)).app _
      ((transpose h).app _ e) = g.app _ (e,j.app (op ⦋1⦌) (mk₁ (𝟙 t))) := by
    have m := Joyal.Marked.evaluate_at h e (nerveEquiv.symm t)
    rw [CategoryTheory.nerve.σ_zero_nerveEquiv_symm] at m
    exact m
  constructor
  · intro r t
    rw [← v]
    exact r _
  intro r z
  obtain ⟨t,rfl⟩ := nerveEquiv.symm.surjective z
  rw [v]
  exact r t

theorem detect_transformation (u : ExactSource E V) (s : Test F)
    (b : IsLocalization (mark (targetWeak n)) j)
    (d : IsLocalization (mark Small.weak) l) {g : A.op ⊗ B ⟶ T}
    (r : Lifts E F (oppositeUnit p) j l g) (f : x ⟶ y) :
    V f ↔ IsoEdge (X := diagrams B T)
      ((transpose g).app _ ((oppositeUnit p).app (op ⦋1⦌) (mk₁ f.op))) := by
  let _ := d.target
  rw [target_test b]
  exact lifted_edges u s d r f

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
