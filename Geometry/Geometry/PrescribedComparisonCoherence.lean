module
public import Geometry.PrescribedComparisonEdges

@[expose] public section

/-! # Coherence of the change of completion and the restrictions through the pure site -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}
open scoped Simplicial
open CategoryTheory.ComposableArrows (mk₀ mk₁ mk₅)
namespace Chain
open Joyal.Marked (Inverts IsLocalization ExtensionTest)
open Joyal.Nerves (mark)
open MonoidalCategory
open SimplicialHo (diagrams)
variable {J : Type 1} [Category.{0} J] {V : MorphismProperty J}
    {E : J ⥤ PositiveDiagram n} {A B T : SSet.{1}}
    {i : nerve Jᵒᵖ ⟶ A} {j : nerve (Targets n) ⟶ B}
    {l : nerve SSet.{0} ⟶ T} {r : nerve (Tests n) ⟶ diagrams (A ⊗ B) T}
structure FiveCoherent {K : SSet.{1}} (s : K _⦋5⦌) : Prop where
  tail : Coherent (K := K) (K.δ 0 s)
  initial : Joyal.IsoEdge (X := K) (K.map (SimplexCategory.mkOfSucc (n := 5) 0).op s)
  total : Joyal.IsoEdge (X := K)
    (K.map (SimplexCategory.mkOfLe (n := 5) 0 5 (by decide)).op s)

theorem five_coherent [T.Quasicategory] [V.ContainsIdentities]
    (h : ExtendsTests E i j l r)
    (a : IsLocalization (mark V.op) i) (b : IsLocalization (mark (targetWeak n)) j)
    (d : Inverts (mark Small.weak) l) :
    FiveCoherent (K := diagrams (A ⊗ B) T) (five r) := by
  constructor
  · rw [zero_five]
    exact coherent h a b d
  · rw [edge_five (fromPrescribed n) _ (face_initial n)]
    exact h.arrow a b d _ (fun z => (equivalent_initial z).weak)
  · rw [edge_five (across n) _ (face_across n)]
    exact h.arrow a b d _ (fun z => (equivalent_across z).weak)

end Chain
end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
