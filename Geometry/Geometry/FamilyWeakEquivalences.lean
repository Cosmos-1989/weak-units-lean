module
public import Geometry.FamilyVertexPullback

@[expose] public section

/-! # Weak equivalences of total spaces and the vertexwise test over arbitrary bases -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections
open Theta.Bisimplex.Total
variable {A B E S K L : Pasting.Simp}

local instance modelForFamilyWeakEquivalences : ModelCategory SSet.{0} := model

theorem weak_arrow (f : Pasting.Map A B) : WeakEquivalence (arrow f) ↔ Pasting.WeakMap f :=
  (weak _).trans (Small.weak_map _)

theorem point_change (u : Pasting.Map S B) (x : S.obj 0) :
    point x ≫ arrow u = point (u.app x) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => u.natural (Pasting.Arrow.drop _) x

theorem fibre_weak {p : Pasting.Map E S} {q : Pasting.Map A B}
    (k : Pasting.KanFibration p) (l : Pasting.KanFibration q)
    (f : Pasting.Map E A) (u : Pasting.Map S B) (e : f.thenMap q = p.thenMap u)
    (h : Pasting.WeakMap f) (d : Pasting.WeakMap u) (x : S.obj 0) :
    Pasting.HEquiv (onFibre f u e x) := by
  have hp : Fibration (arrow p) := (criterion _).mpr k
  have hq : Fibration (arrow q) := (criterion _).mpr l
  have r := Fibres.restrict hp hq (congrArg arrow e) ((weak_arrow _).mpr h) ((weak_arrow _).mpr d)
  have j := r (point x) (at_point p x) (by rw [point_change]; exact at_point q (u.app x))
    (arrow (onFibre f u e x)) rfl (to_point _ _)
  exact Pasting.KanTest.detect ((Pasting.weakMap_iff _).mp ((weak_arrow _).mp j))
    (Pasting.Over.kan p k x) (Pasting.Over.kan q l _)

theorem bundle_weak {M N : Bundle S} (f : M.Hom N) :
    (bundles S).weak f ↔ Pasting.WeakMap f.val :=
  ⟨bundle_total_weak f,fun w => fibre_weak M.kan N.kan f.val (Pasting.identity S) f.property w
    ((Pasting.weakMap_iff _).mpr (Pasting.KanTest.of_equiv ⟨Pasting.identity _,.refl _,.refl _⟩))⟩

theorem sections_test {M N : Bundle S} (f : M.Hom N) :
    (diagrams S).weak (send f) ↔ WeakEquivalence (arrow f.val) :=
  (sections_iff f).trans ((bundle_weak f).trans (weak_arrow f.val).symm)

theorem diagonal_test {M N : Diagram S} (f : M.Hom N) :
    (diagrams S).weak f ↔ WeakEquivalence (arrow (Theta.Bisimplex.diagMap f.val)) :=
  (realize_iff f).symm.trans ((bundle_weak _).trans (weak_arrow _).symm)

end Sections
end
end WeakUnits.Geometry.KanQuillen
