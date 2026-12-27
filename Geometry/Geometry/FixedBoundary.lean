module
public import Geometry.DiscretePresheaves
public import Geometry.BoundaryCells

@[expose] public section

/-! # The natural fixed-boundary span and strict four-category of Lemma 6.1 -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site ComponentsOfSpace

namespace Boundary
variable {n : ℕ} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
variable (a : Transform N.const (T.pull (Reduction.top n).i))

/-- The apex is the actual simplicial pullback. Both legs are
natural transformations of topological presheaves. -/
def left : Sites.topological (assigned a) ⟶ Sites.constant (assigned a).pi :=
  Sites.quotient _

def right : Sites.topological (assigned a) ⟶ Sites.topological T :=
  Sites.map (assignedMap a)

theorem natural (b : Transform M.const (U.pull (Reduction.top n).i))
    (g : NatMap N M) (f : Transform T U)
    (e : a.thenMap (f.pull (Reduction.top n).i) = g.const.thenMap b) :
    Sites.map (assignedChange g f e) ≫ left b =
      left a ≫ Sites.onSets (assignedChange g f e).pi ∧
    Sites.map (assignedChange g f e) ≫ right b = right a ≫ Sites.map f ∧
    (assignedLower a).to.seq ((assignedChange g f e).pi.pull (Reduction.top n).i) =
      g.seq (assignedLower b).to :=
  ⟨Sites.quotient_natural _,Sites.square _ _ _ _ (assigned_natural g f e).2.1,
    (assigned_natural g f e).2.2⟩

structure Conclusion : Prop where
  simplicial : AssignedConclusion a
  strict : Nonempty (PresentationByCategory (assigned a).pi)
  realization : Sites.map (assigned a).toPi ≫ (Sites.collapse (assigned a).pi).hom = left a
  objects : ∀ x, ZeroType ((assigned a).obj x)
  lifts : ∀ i, Fibrewise.Universal ((left a).app i).hom
  closed : ∀ p : TopPair N, IsClosed (region a p)
  fourCells : ∀ p : TopPair N, Fibrewise.Universal (project a p)
  indexing : ∀ (p : TopPair N) (x y : region a p), project a p x = project a p y ↔ Joined x y
  representatives : ∀ (p : TopPair N) (x : region a p), ContractibleSpace (pathComponent x)

theorem fixed_boundary (b : PresentationByCategory N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) (k : (topRim n).ZeroFibres T) :
    Conclusion a := by
  have e := assigned_boundary a b.strict f k
  exact ⟨e,⟨assignedCategory a b f k⟩,Sites.quotient_is_realized _,
    fun x => zeroType (e.weak x), Sites.reduce (assigned a) e.weak,
    fun p => Boundary.closed _ _ _, fun p => reduce_boundary a p k,same_cell a,
    fun p => classes_contractible a p k⟩

end Boundary

/-- The restriction of the strict nerve to Θ₃ is identified with B
by assignedLower. The cell index is a homeomorphism on π₀. -/
theorem lemma_6_1 {B : SetPre (theta 3)} {X : Pre (theta 4)}
    (a : Transform B.const (X.pull (Reduction.top 3).i))
    (b : PresentationByCategory B) (f : SegalFibrant (Support.thetaSystem 4) X) :
    (Support.thetaSystem 4).Segal (assigned a) ∧
    ((topRim 3).ZeroFibres X → Boundary.Conclusion a ∧
      ∀ p : TopPair B, Nonempty (ZerothHomotopy (Boundary.region a p) ≃ₜ Boundary.cells a p)) :=
  ⟨assigned_segal a b.strict f,
    fun k => ⟨Boundary.fixed_boundary a b f k,fun p => ⟨Boundary.classify a p⟩⟩⟩

end
end WeakUnits.Geometry
