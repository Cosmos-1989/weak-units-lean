module
public import Geometry.ExactGlobeSquare

@[expose] public section

/-! # The fixed-boundary lemma with literal equality of sets and both face formulas -/

namespace WeakUnits.Geometry.Sites.Skeleton.Exact
open CategoryTheory Opposite Limits SSet
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
noncomputable section
variable {n : ℕ} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))
open Prescribed (apex piece classify onComponents globe)

variable {B : SetPre (theta n)} {X : Full (theta (n+1))}

abbrev tags (u : simplicial B.const ⟶ res (Reduction.top n).i ⋙ X) :=
  Σ p : TopPair B, π₀ (complex u p : SSet)

structure Result (u : simplicial B.const ⟶ res (Reduction.top n).i ⋙ X)
    (D : SetPre (theta (n+1))) (q : fixedBoundary u ⟶ simplicial D.const) : Prop where
  category : Nonempty (PresentationByCategory D)
  low : D.pull (Reduction.top n).i = B
  high : D.obj (topGlobe (n+1)).obj = tags u
  sides : ∀ (p : TopPair B) (c : π₀ (complex u p : SSet)) (j : Bool),
    cast (congrArg (fun F => F.obj (topGlobe n).obj) low)
      (D.res ((topRim n).face j) (cast high.symm ⟨p,c⟩)) = p.side j
  weak : pointwise _ q
  trivial : ∀ i, Small.Trivial (q.app i)
  fibres : ∀ p : TopPair B, ∃ m : (complex u p : SSet) ⟶ (fixedBoundary u).obj (globe n),
    m ≫ (labelling u).ambient.app (globe n) = (complex u p).ι ∧
    ∀ z, (q.app (globe n)).app (op ⦋0⦌) (m.app (op ⦋0⦌) z) =
      cast high.symm ⟨p,π₀.mk z⟩

theorem fixed (u : simplicial B.const ⟶ res (Reduction.top n).i ⋙ X)
    (s : PresentationByCategory B) (k : SegalSpace.Local (Support.thetaSystem (n+1)) X)
    (h : Sites.Truncated X) :
    ∃ D : SetPre (theta (n+1)), ∃ q : fixedBoundary u ⟶ simplicial D.const, Result u D q := by
  obtain ⟨Y,rfl⟩ := ranges X
  obtain ⟨v,rfl⟩ := (transformations B.const (Y.pull (Reduction.top n).i)).surjective u
  have f := (SegalSpace.local_iff _ _).mp k
  have t : (topRim n).ZeroFibres Y := (zero_fixed (topRim n) (simplicial Y)).mp h
  exact ⟨nerve v,projection v,⟨strict v s f t⟩,restriction v,top_cells v,face v,weak v s f t,
    trivial v s f t,fun p => ⟨Prescribed.injection v p,Prescribed.projection v p,vertex v p⟩⟩

theorem lemma_6_1 {B : SetPre (theta 3)} {X : Full (theta 4)}
    (u : simplicial B.const ⟶ res (Reduction.top 3).i ⋙ X)
    (s : PresentationByCategory B) (k : Complete X) (h : Sites.Truncated X) :
    Conclusion u ∧
    ∃ D : SetPre (theta 4), ∃ q : fixedBoundary u ⟶ simplicial D.const, Result u D q :=
  ⟨Skeleton.lemma_6_1 u s k,fixed u s
    ((SegalSpace.local_iff _ _).mpr ((complete_iff _).mp k).fibrant) h⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Exact
