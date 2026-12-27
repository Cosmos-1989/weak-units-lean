module
public import Geometry.BisimplicialComparison
public import Geometry.ClassifyingSpaces

@[expose] public section

/-! # The comparison on Mathlib nerves of weak functor categories -/

namespace WeakUnits.Geometry.Strings
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
universe u v
variable {C D : Ordinary.Relative.{u,v}} {m n k l : ℕ}

open scoped Topology Topology.Homotopy
open Rezk.Kan (Resolved)
variable {A B : Ordinary.Relative.{1,0}} [(weak A).IsMultiplicative] [(weak B).IsMultiplicative]
    {F : Ordinary.RelFun A B}

abbrev realization (A : Ordinary.Relative.{1,0}) [(weak A).IsMultiplicative] (k : ℕ) :=
  SSet.toTop.obj (CategoryTheory.nerve (Diagrams A k))

def onStrings (F : Ordinary.RelFun A B) (k : ℕ) : C(realization A k, realization B k) :=
  (SSet.toTop.map (CategoryTheory.nerveMap (send F k))).hom

def presentation (A : Ordinary.Relative.{1,0}) [(weak A).IsMultiplicative] (k : ℕ) :
    Classifying.level (Rezk.nerve A) k ≃ₜ realization A k :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (toNerve A k))

theorem presentation_natural (F : Ordinary.RelFun A B) (k : ℕ)
    (x : Classifying.level (Rezk.nerve A) k) :
    presentation B k (Classifying.onLevel (Rezk.nerveMap F) k x) =
      onStrings F k (presentation A k x) := by
  have w := congrArg SSet.toTop.map (natural F k)
  rw [SSet.toTop.map_comp,SSet.toTop.map_comp] at w
  exact ConcreteCategory.congr_hom w x

def equiv (h : Resolved (Rezk.nerveMap F)) (k : ℕ) :
    ContinuousMap.HomotopyEquiv (realization A k) (realization B k) :=
  ((presentation A k).symm.toHomotopyEquiv.trans (Classifying.equivalence h k)).trans
    (presentation B k).toHomotopyEquiv

theorem equiv_map (h : Resolved (Rezk.nerveMap F)) (k : ℕ) :
    (equiv h k).toFun = onStrings F k := by
  apply ContinuousMap.ext
  intro x
  exact (presentation_natural F k ((presentation A k).symm x)).trans
    (congrArg (onStrings F k) ((presentation A k).apply_symm_apply x))

/-- All degrees are computed before Rezk completion. -/
def RowEquivalence (F : Ordinary.RelFun A B) : Prop :=
  ∀ k : ℕ,
    (∃ E : ContinuousMap.HomotopyEquiv (realization A k) (realization B k),
      E.toFun = onStrings F k) ∧
    (∃ e : ZerothHomotopy (realization A k) ≃ₜ ZerothHomotopy (realization B k),
      ∀ x, e (.mk x) = .mk (onStrings F k x)) ∧
    ∀ (x : realization A k) (n : ℕ),
      ∃ e : π_ (n+1) (realization A k) x ≃* π_ (n+1) (realization B k) (onStrings F k x),
        ∀ p : Ω^ (Fin (n+1)) (realization A k) x, e ⟦p⟧ = ⟦Based.image (onStrings F k) p⟧

theorem rows (h : Resolved (Rezk.nerveMap F)) : RowEquivalence F := by
  intro k
  rw [← equiv_map h k]
  let E := equiv h k
  exact ⟨⟨E,rfl⟩,⟨Based.componentIso E,fun _ => rfl⟩,fun x n =>
    ⟨Based.groupIso (Fin (n+1)) E x,fun p => Based.groupIso_apply E p⟩⟩

end
end WeakUnits.Geometry.Strings
