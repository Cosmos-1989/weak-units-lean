module
public import Geometry.BoundaryVertices
public import Geometry.KanPullback

@[expose] public section

/-! # Fixed two-face complexes are the inverse images of vertices of the actual right extension -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}
variable {n : ℕ}

namespace GlobeBoundary
open Theta.UniversalPair Theta.Collapse

theorem mem_vertex (g : K ⟶ L) (v : L _⦋0⦌) (j : SimplexCategoryᵒᵖ) (x : K.obj j) :
    x ∈ ((SSet.Subcomplex.ofSimplex v).preimage g).obj j ↔
      g.app j x = (SSet.const (X := K) (Y := L) v).app j x := by
  rw [SSet.Subcomplex.preimage_obj,Set.mem_preimage,SSet.Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f,h⟩
    obtain rfl := Subsingleton.elim f (SimplexCategory.const _ _ 0)
    exact h.symm
  exact fun h => ⟨_,h.symm⟩

theorem faces_ext (T : Full (theta n)) {j : SimplexCategoryᵒᵖ} {x y : (top T).obj j}
    (h : ∀ e, (project T e).app j x = (project T e).app j y) : x = y := by
  exact Limits.Types.ext_of_isPullback ((compatible T).app j) (h false) (h true)

variable (A : Full (theta (n+1)))

theorem fibre (p : Sides ((read A).level 0)) :
    Sites.fixed A (topRim n) p =
      (SSet.Subcomplex.ofSimplex (atPair A p)).preimage (compare A) := by
  refine Subfunctor.ext <| funext fun j => Set.ext fun x => ?_
  rw [Sites.mem_fixed,mem_vertex]
  have side_eq (e : Bool) :
      SSet.const (X := A.obj (Prescribed.globe n)) (atPair A p) ≫ project (lower A) e =
        SSet.const (Y := ball (lower A)) (p.side e) := by
    rw [SSet.const_comp,projection]
  constructor
  · intro h
    apply faces_ext
    intro e
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (compare_project A e) j) x).trans
      ((h e).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (side_eq e) j) x).symm)
  intro h e
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (compare_project A e) j) x).symm.trans
    ((congrArg ((project (lower A) e).app j) h).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (side_eq e) j) x))

theorem detection : Sites.Truncated A ↔
    ∀ v : (top (lower A)) _⦋0⦌,
      Small.ZeroType ((SSet.Subcomplex.ofSimplex v).preimage (compare A) : SSet) := by
  constructor
  · intro h v
    obtain ⟨p,rfl⟩ := (atPair A).surjective v
    rw [← fibre A p]
    exact h p
  intro h p
  rw [fibre A p]
  exact h _

end GlobeBoundary

end
end WeakUnits.Geometry.Sites.Skeleton
