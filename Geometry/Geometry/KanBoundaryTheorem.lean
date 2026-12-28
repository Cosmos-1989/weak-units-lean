module
public import Geometry.PrescribedCellMaps

@[expose] public section

/-! # Lemma 6.1 for the chosen extensions, pullback and component functor on Mathlib presheaves -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits SSet
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
noncomputable section
variable {n : ℕ} {N : SetPre (theta n)} {T : Full (theta (n+1))}
  (a : simplicial N.const ⟶ res (Reduction.top n).i ⋙ T)

open Prescribed (globe)

def labelling : Label (Reduction.top n).i := ⟨simplicial N.const,T,a⟩

abbrev fixedBoundary := (labelling a).apex

abbrev complex (p : TopPair N) :=
  Sites.fixed T (topRim n) (TopPair.labelled p
    (T := read T) ((target N.const (res (Reduction.top n).i ⋙ T)).symm a))

structure Components : Prop where
  zero : ∀ x, Small.ZeroType ((fixedBoundary a).obj x)
  trivial : ∀ x, Small.Trivial ((quotient (fixedBoundary a)).app x)
  weak : pointwise _ (quotient (fixedBoundary a))
  strict : Nonempty (PresentationByCategory (classes (fixedBoundary a)))
  fibres : ∃ j : SetIso N ((classes (fixedBoundary a)).pull (Reduction.top n).i),
    ∀ p : TopPair N, Nonempty (π₀ (complex a p : SSet) ≃
      TopPair.Cells (classes (fixedBoundary a)) j p)

structure Conclusion : Prop where
  segal : SegalSpace.Local (Support.thetaSystem (n+1)) (fixedBoundary a)
  squares : ∀ x, (labelling a).FibrantSquare x
  fibration : (tests _).rlp (labelling a).boundary
  lower : ∃ e : simplicial N.const ≅ res (Reduction.top n).i ⋙ fixedBoundary a,
    e.hom ≫ (res (Reduction.top n).i).whiskerLeft (labelling a).ambient = a
  sum : ∃ e : (fixedBoundary a).obj (globe n) ≅ ∐ fun p => (complex a p : SSet),
    ∀ p, Sigma.ι (fun p => (complex a p : SSet)) p ≫ e.inv ≫
      (labelling a).ambient.app (globe n) = (complex a p).ι
  truncated : Sites.Truncated T → Components a

theorem fixed_boundary (s : PresentationByCategory N)
    (k : SegalSpace.Local (Support.thetaSystem (n+1)) T) : Conclusion a := by
  obtain ⟨X,rfl⟩ := ranges T
  obtain ⟨v,rfl⟩ := (transformations N.const (X.pull (Reduction.top n).i)).surjective a
  have f : SegalFibrant (Support.thetaSystem (n+1)) X :=
    (SegalSpace.local_iff _ _).mp k
  refine ⟨Prescribed.local_apex v s.strict f,Prescribed.square v f,
    boundary_fibration (thetaBasis n) (Prescribed.P v) k.1,
    ⟨Prescribed.below v,Prescribed.below_ambient v⟩,⟨Prescribed.split v,?_⟩,?_⟩
  · intro p
    exact (congrArg (fun m => m ≫ (Prescribed.split v).inv ≫
      (Prescribed.P v).ambient.app (globe n)) (Prescribed.split_injection v p).symm).trans
      (by rw [Category.assoc,Iso.hom_inv_id_assoc]
          exact Prescribed.projection v p)
  intro h
  have w : (topRim n).ZeroFibres X := (zero_fixed (topRim n) (simplicial X)).mp h
  have z := Prescribed.objectwise v s.strict f w
  exact ⟨z,quotient_trivial z,quotient_weak z,⟨Prescribed.category v s f w⟩,
    ⟨Prescribed.lower v,fun p => ⟨Prescribed.classify v p⟩⟩⟩

end
end WeakUnits.Geometry.Sites.Skeleton
