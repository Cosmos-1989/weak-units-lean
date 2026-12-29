module
public import Geometry.PointwiseCube
public import Geometry.TupleNaturalComparison

@[expose] public section

/-! # Transport of strict and derived tuple fibres along weak maps of cospans -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Presented (fibrantDiagrams)
variable {I : Theta.Cat}
namespace Index
variable {x y : Index I} {U V : Full (delta I)} {m : ℕ}

theorem fibre_weak (f : x ⟶ y) (h : Fibrant x.base) (k : Fibrant y.base)
    (u : pointwise I (onRow f)) (v : pointwise I (onVertices f)) :
    pointwise I (onFibre f) := by
  refine Evaluation.pointwise_cube (strict x.base x.points) (strict y.base y.points)
    (m := onFibre f) (u := onRow f) (y := 𝟙 _) (t := onVertices f)
    (onFibre_forget f) (Subsingleton.elim _ _) (evaluation f)
    (by rw [Category.id_comp,point]) (fibrantDiagrams I)
    (input x.base x.len h).2.2 (input y.base y.len k).2.2 u ?_ v
  let := Recognition.model (fibrantDiagrams I)
  exact (Presented.basic_iff _).mp ((Recognition.equivalences _ _).mp (by infer_instance))

theorem derived_weak_iff (f : x ⟶ y) (h : Fibrant x.base) (k : Fibrant y.base) :
    pointwise I (onDerived f) ↔ pointwise I (onFibre f) := by
  let := Recognition.model (fibrantDiagrams I)
  have test {A B : Full I} (p : A ⟶ B) :=
    (Recognition.equivalences (fibrantDiagrams I) p).trans (Presented.basic_iff p)
  have hx : WeakEquivalence (component x) := (test _).mpr (comparison_weak x h).1
  have hy : WeakEquivalence (component y) := (test _).mpr (comparison_weak y k).1
  rw [← test,← test]
  constructor
  · intro a
    exact weakEquivalence_of_postcomp_of_fac (natural f)
  intro a
  exact weakEquivalence_of_precomp_of_fac (natural f).symm

end Index
end
end WeakUnits.Geometry.Sites.InnerTuples
