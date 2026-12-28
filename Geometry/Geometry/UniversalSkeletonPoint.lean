module
public import Geometry.DiscreteVertexFibre

@[expose] public section

/-! # Every vertex of the matching object comes from the identity labelling of a strict skeleton -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}
variable {n : ℕ}

namespace AtShape
open Theta.Strings.Representable
variable (z : (theta (n+1)).Obj) (B : Full (theta n))

abbrev nerve := simplicial (lowerNerve z).const
abbrev space := ((ran (Reduction.top n).i).obj B).obj (op z)
abbrev labels := nerve z ⟶ B

def classify : labels z B ≃ (space z B) _⦋0⦌ :=
  (vertices _ _).trans (((atSkeleton z B).symm.app (op ⦋0⦌)).toEquiv)

def universal : (space z (nerve z)) _⦋0⦌ := classify z _ (𝟙 _)

theorem universal_property (a : labels z B) :
    (((ran (Reduction.top n).i).map a).app (op z)).app _ (universal z) = classify z B a := by
  have h : (atSkeleton z (nerve z)).inv ≫ ((ran (Reduction.top n).i).map a).app (op z) =
      post (nerve z) a ≫ (atSkeleton z B).inv := by
    rw [Iso.inv_comp_eq,← Category.assoc,Iso.eq_comp_inv]
    exact map_target z _ a
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (vertices _ _ (𝟙 (nerve z)))

theorem unique (v : (space z B) _⦋0⦌) :
    ∃! a : labels z B, (((ran (Reduction.top n).i).map a).app (op z)).app _ (universal z) = v := by
  simp only [universal_property]
  exact (classify z B).bijective.existsUnique v

abbrev values := (UniversalPair.codiscrete (lowerNerve z)).obj z

def discrete : space z (nerve z) ≅ Small.discrete (values z) :=
  (strictExtension (lowerNerve z)).app (op z)

end AtShape

end
end WeakUnits.Geometry.Sites.Skeleton
