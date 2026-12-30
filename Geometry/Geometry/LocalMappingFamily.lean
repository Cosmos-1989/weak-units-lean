module
public import Geometry.MarkedComparisonEdges

@[expose] public section

/-! # Identifying every vertex and every weak comparison in a lifted family -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}

open Joyal.Marked (Inverts IsLocalization ExtensionTest boxes)
open Joyal.Nerves (mark)
open MonoidalCategory
open SimplicialHo (Related)
open scoped Simplicial
variable {J : Type 1} [Category.{0} J] {V : MorphismProperty J}
    {E : J ⥤ PositiveDiagram n} {F G : Pairs n ⥤ SSet.{0}}
    {A B T : SSet.{1}} {i : nerve Jᵒᵖ ⟶ A} {j : nerve (Targets n) ⟶ B}
    {l : nerve SSet.{0} ⟶ T}
open SimplicialHo (diagrams)
open CategoryTheory.ComposableArrows (mk₀ mk₁ mk₄)
open MonoidalClosed
variable {r : nerve (Tests n) ⟶ diagrams (A ⊗ B) T}
def entry (r : nerve (Tests n) ⟶ diagrams (A ⊗ B) T) (s : Test F) : A ⊗ B ⟶ T :=
  (Joyal.vertices _ _).symm (r.app (op ⦋0⦌) (mk₀ s.name))

theorem ExtendsTests.entry_at (h : ExtendsTests E i j l r) (s : Test F) :
    (i ⊗ₘ j) ≫ entry r s = raw E F ≫ l := by
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (mk₀ s.name)
  apply (Joyal.vertices _ _).injective
  rw [← Joyal.vertices_pre,entry,Equiv.apply_symm_apply]
  exact k.trans (indexed_at E l s)

theorem ExtendsTests.arrow [T.Quasicategory] [V.ContainsIdentities]
    (h : ExtendsTests E i j l r) (a : IsLocalization (mark V.op) i)
    (b : IsLocalization (mark (targetWeak n)) j) (d : Inverts (mark Small.weak) l)
    {x y : Tests n} (p : x ⟶ y) (w : ∀ z, Small.weak (p.hom.app z)) :
    Joyal.IsoEdge (X := diagrams (A ⊗ B) T) (r.app (op ⦋1⦌) (mk₁ p)) :=
  Joyal.Nerves.family_local_edge (allTests E) a b d h p (fun z => w ((arguments E).obj z))

namespace Chain

def mapped (r : nerve (Tests n) ⟶ diagrams (A ⊗ B) T) :=
  r.app (op ⦋4⦌) (simplex n)

theorem mapped_edge {x y : Tests n} (p : x ⟶ y) (u : ⦋1⦌ ⟶ ⦋4⦌)
    (h : edgeOf (T := nerve (Tests n)) (simplex n) u = mk₁ p)
    (r : nerve (Tests n) ⟶ diagrams (A ⊗ B) T) :
    edgeOf (T := diagrams (A ⊗ B) T) (mapped r) u = r.app (op ⦋1⦌) (mk₁ p) := by
  rw [← h]
  exact (ConcreteCategory.congr_hom (r.naturality u.op)
    (show (nerve (Tests n)) _⦋4⦌ from simplex n)).symm

end Chain

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
