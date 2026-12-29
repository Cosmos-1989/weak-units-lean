module
public import Geometry.TuplePointFactorization

@[expose] public section

/-! # Functoriality of the resolved pullback of a tuple of vertices -/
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

abbrev derivedAt (x : Index I) := resolvedFibre x.base x.points
abbrev value (x : Index I) : derivedAt x ⟶ row x.base x.len := pullback.fst _ _
abbrev liftPoint (x : Index I) : derivedAt x ⟶ middle x := pullback.snd _ _

theorem compatibility (x : Index I) :
    value x ≫ evaluate x.base x.len = liftPoint x ≫ project x := pullback.condition

theorem derived_condition (f : x ⟶ y) :
    (value x ≫ onRow f) ≫ evaluate y.base y.len =
      (liftPoint x ≫ onMiddle f) ≫ project y := by
  rw [Category.assoc,evaluation,← Category.assoc,compatibility,Category.assoc,
    Category.assoc,onMiddle_project]

def onDerived (f : x ⟶ y) : derivedAt x ⟶ derivedAt y :=
  pullback.lift _ _ (derived_condition f)

theorem onDerived_value (f : x ⟶ y) :
    onDerived f ≫ value y = value x ≫ onRow f := pullback.lift_fst _ _ _
theorem onDerived_lift (f : x ⟶ y) :
    onDerived f ≫ liftPoint y = liftPoint x ≫ onMiddle f := pullback.lift_snd _ _ _

def derivedFibre (I : Theta.Cat) : Index I ⥤ Full I where
  obj := derivedAt
  map := onDerived
  map_id x := by
    apply pullback.hom_ext
    · rw [onDerived_value,show onRow (𝟙 x) = 𝟙 _ from (rows I).map_id _,Category.comp_id,
        Category.id_comp]
    rw [onDerived_lift,onMiddle_id,Category.comp_id,Category.id_comp]
  map_comp f g := by
    apply pullback.hom_ext
    · rw [onDerived_value,onRow_comp,Category.assoc,onDerived_value,
        ← Category.assoc (onDerived f),onDerived_value,Category.assoc]
    rw [onDerived_lift,onMiddle_comp,Category.assoc,onDerived_lift,
      ← Category.assoc (onDerived f),onDerived_lift,Category.assoc]

end Index
end
end WeakUnits.Geometry.Sites.InnerTuples
