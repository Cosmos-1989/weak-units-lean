module
public import Geometry.TupleVertexOperators

@[expose] public section

/-! # The strict tuple fibre as a functor of diagrams with varying marked rows -/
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

abbrev strictAt (x : Index I) := fibre x.base x.points
abbrev forget (x : Index I) := includeFibre x.base x.points

theorem strict_condition (f : x ⟶ y) :
    (forget x ≫ onRow f) ≫ evaluate y.base y.len =
      terminal.from _ ≫ tuplePoint y.base y.points := by
  rw [Category.assoc,evaluation,← Category.assoc,forget,(strict _ _).w,Category.assoc,point]

def onFibre (f : x ⟶ y) : strictAt x ⟶ strictAt y :=
  (strict _ _).lift _ _ (strict_condition f)

theorem onFibre_forget (f : x ⟶ y) :
    onFibre f ≫ forget y = forget x ≫ onRow f :=
  (strict _ _).lift_fst _ _ (strict_condition f)

theorem ext_strict {P : Full I} {a b : P ⟶ strictAt x}
    (e : a ≫ forget x = b ≫ forget x) : a = b :=
  (strict _ _).hom_ext e (Subsingleton.elim _ _)

def fixedFibre (I : Theta.Cat) : Index I ⥤ Full I where
  obj := strictAt
  map := onFibre
  map_id x := by
    apply ext_strict
    rw [onFibre_forget,show onRow (𝟙 x) = 𝟙 _ from (rows I).map_id _,Category.comp_id,
      Category.id_comp]
  map_comp f g := by
    apply ext_strict
    rw [onFibre_forget,onRow_comp,Category.assoc,onFibre_forget,← Category.assoc (onFibre f),
      onFibre_forget,Category.assoc]

end Index
end
end WeakUnits.Geometry.Sites.InnerTuples
