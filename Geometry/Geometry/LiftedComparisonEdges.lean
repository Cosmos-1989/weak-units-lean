module
public import Geometry.MarkedTestIntervals

@[expose] public section

/-! # Arbitrary localizations carry the entire five-simplex into equivalences -/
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
def AllEdges {K : SSet.{1}} (s : K _⦋5⦌) : Prop :=
  ∀ u : ⦋1⦌ ⟶ ⦋5⦌, Joyal.IsoEdge (X := K) (K.map u.op s)

theorem input_edge (u : ⦋1⦌ ⟶ ⦋5⦌) (t : Pairs n) :
    Small.weak ((((nerve (Tests n)).map u.op (extended n)).hom).hom.app t) := by
  have h : (u.toOrderHom 0).val ≤ (u.toOrderHom 1).val :=
    u.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  exact weak_extended (u.toOrderHom 0).val (u.toOrderHom 1).val h
    (Nat.le_of_lt_succ (u.toOrderHom 1).isLt) t

theorem all_edges [T.Quasicategory] [V.ContainsIdentities] (h : LiftedTests E i j l r)
    (a : IsLocalization (mark V.op) i) (b : IsLocalization (mark (targetWeak n)) j)
    (d : Inverts (mark Small.weak) l) :
    AllEdges (K := diagrams (A ⊗ B) T) (five r) := by
  intro u
  let p := (nerve (Tests n)).map u.op (extended n)
  rw [edge_five p.hom u (ComposableArrows.mk₁_hom p).symm]
  exact h.edge a b d p.hom (input_edge u)

end Chain
end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
