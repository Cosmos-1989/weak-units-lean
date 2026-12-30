module
public import Geometry.DirectedRepresentatives

@[expose] public section

/-! # Reflecting a transformation identity to an actual two-simplex -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
/-- In a quasicategory an equation between edge classes with fixed sides
has a two-simplex with exactly those sides. -/
theorem triangle_of_comp [Y.Quasicategory]
    {l r d : Δ[1] ⊗ X ⟶ Y}
    {a b c : Diag X Y} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    (i : Represents f (directed l)) (j : Represents g (directed r))
    (k : Represents h (directed d)) (q : f ≫ g = h) : Triangle l r d := by
  have := diagrams_quasi X Y
  obtain ⟨e,el,ef⟩ := i
  obtain ⟨m,mr,mg⟩ := j
  obtain ⟨u,ud,uh⟩ := k
  obtain ⟨w⟩ := (comp_iff (f := e) (g := m) (h := u)).mpr
    (by rw [ef,mg,uh]; exact q)
  let s := untranspose (SSet.yonedaEquiv.symm w.simplex)
  have z : SSet.yonedaEquiv (transpose s) = w.simplex := by
    unfold s
    rw [transpose_back,Equiv.apply_symm_apply]
  refine ⟨s,?_,?_,?_⟩
  · apply (directedEquiv X Y).injective
    exact (face s 2).symm.trans (by rw [z,w.d₂,el]; rfl)
  · apply (directedEquiv X Y).injective
    exact (face s 0).symm.trans (by rw [z,w.d₀,mr]; rfl)
  · apply (directedEquiv X Y).injective
    exact (face s 1).symm.trans (by rw [z,w.d₁,ud]; rfl)

end
end WeakUnits.Geometry.Joyal.Flow
