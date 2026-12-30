module
public import Geometry.LocalMappingFamily

@[expose] public section

/-! # The lifted four-simplex and its five specified equivalences -/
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
namespace Chain

def invertible {K : SSet.{1}} (s : K _⦋4⦌) (u : ⦋1⦌ ⟶ ⦋4⦌) : Prop :=
  Joyal.IsoEdge (X := K) (edgeOf (T := K) s u)

structure Coherent {K : SSet.{1}} (s : K _⦋4⦌) : Prop where
  project : invertible (K := K) s (SimplexCategory.mkOfSucc (n := 4) 0)
  derive : invertible (K := K) s (SimplexCategory.mkOfSucc (n := 4) 1)
  pure : invertible (K := K) s (SimplexCategory.mkOfSucc (n := 4) 2)
  rows : invertible (K := K) s (SimplexCategory.mkOfSucc (n := 4) 3)
  direct : invertible (K := K) s (SimplexCategory.mkOfLe (n := 4) 0 4 (by decide))

theorem coherent [T.Quasicategory] [V.ContainsIdentities] (h : ExtendsTests E i j l r)
    (a : IsLocalization (mark V.op) i) (b : IsLocalization (mark (targetWeak n)) j)
    (d : Inverts (mark Small.weak) l) :
    Coherent (K := diagrams (A ⊗ B) T) (mapped r) := by
  have k {x y : Tests n} (p : x ⟶ y) {u : ⦋1⦌ ⟶ ⦋4⦌}
      (g : edgeOf (T := nerve (Tests n)) (simplex n) u = mk₁ p)
      (w : ∀ z, Small.weak (p.hom.app z)) :
      invertible (K := diagrams (A ⊗ B) T) (mapped r) u := by
    rw [invertible,mapped_edge p u g]
    exact h.arrow a b d p w
  exact ⟨k (project n) (face_project n) (fun z => (comparisons z).project.weak),
    k (derive n) (face_derive n) (fun z => (comparisons z).derived.weak),
    k (pure n) (face_pure n) (fun z => (comparisons z).pureSite.weak),
    k (rows n) (face_rows n) (fun z => (comparisons z).rectangle.weak),
    k (direct n) (face_direct n) (fun z => (comparisons z).grid.weak)⟩

end Chain

theorem ExactSource.coherent [V.ContainsIdentities] [T.Quasicategory] (u : ExactSource E V)
    (a : ExtensionTest (mark V.op) i) (b : ExtensionTest (mark (targetWeak n)) j)
    (d : Inverts (mark Small.weak) l) :
    ∃ r, ExtendsTests E i j l r ∧
      (∀ {F : Pairs n ⥤ SSet.{0}} (s : Test F),
        (i ⊗ₘ j) ≫ entry r s = raw E F ≫ l) ∧
      Chain.Coherent (K := diagrams (A ⊗ B) T) (Chain.mapped r) := by
  obtain ⟨r,h⟩ := u.extends_tests a b d
  exact ⟨r,h,fun {_} => h.entry_at,Chain.coherent h a.localization b.localization d⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
