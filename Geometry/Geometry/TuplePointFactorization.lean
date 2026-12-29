module
public import Geometry.TupleVertexOperators

@[expose] public section

/-! # One functorial factorization of the tuple point for all operators -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp move_natural)
open Theta.Positive.Unital.Ordinal (atVertex)
variable {I : Theta.Cat}
namespace Index
variable {x y z : Index I} {U V : Full (delta I)} {l m n : ℕ}

abbrev selected (x : Index I) := tuplePoint x.base x.points
abbrev middle (x : Index I) := (resolution x.base x.points).Z
abbrev insert (x : Index I) := (resolution x.base x.points).i
abbrev project (x : Index I) := (resolution x.base x.points).p

theorem factor (x : Index I) : insert x ≫ project x = selected x :=
  (resolution x.base x.points).fac

def changePoint (f : x ⟶ y) : Arrow.mk (selected x) ⟶ Arrow.mk (selected y) :=
  Arrow.homMk (𝟙 _) (onVertices f) (by
    change 𝟙 _ ≫ selected y = selected x ≫ onVertices f
    rw [Category.id_comp,point])

def onMiddle (f : x ⟶ y) : middle x ⟶ middle y :=
  (factoring I).mapZ (changePoint f)

theorem onMiddle_insert (f : x ⟶ y) : insert x ≫ onMiddle f = insert y := by
  exact ((factoring I).i_mapZ (changePoint f)).trans (Category.id_comp _)

theorem onMiddle_project (f : x ⟶ y) :
    onMiddle f ≫ project y = project x ≫ onVertices f :=
  (factoring I).mapZ_p (changePoint f)

theorem onMiddle_id (x : Index I) : onMiddle (𝟙 x) = 𝟙 _ := by
  have e : changePoint (𝟙 x) = 𝟙 _ := by
    apply Arrow.hom_ext
    · rfl
    exact onVertices_id _
  rw [onMiddle,e,(factoring I).mapZ_id]

theorem onMiddle_comp (f : x ⟶ y) (g : y ⟶ z) :
    onMiddle (f ≫ g) = onMiddle f ≫ onMiddle g := by
  have e : changePoint (f ≫ g) = changePoint f ≫ changePoint g := by
    apply Arrow.hom_ext
    · exact (Category.id_comp _).symm
    exact onVertices_comp f g
  exact (congrArg (factoring I).mapZ e).trans ((factoring I).mapZ_comp _ _)

end Index
end
end WeakUnits.Geometry.Sites.InnerTuples
