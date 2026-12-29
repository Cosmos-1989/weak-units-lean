module
public import Geometry.TupleStrictFunctor
public import Geometry.TupleResolvedFunctor

@[expose] public section

/-! # The comparison from strict to derived fibres is natural in diagrams and outer operators -/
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

theorem compatible (x : Index I) :
    forget x ≫ evaluate x.base x.len = (terminal.from _ ≫ insert x) ≫ project x := by
  rw [Category.assoc,factor]
  exact (strict _ _).w

def component (x : Index I) : strictAt x ⟶ derivedAt x :=
  pullback.lift _ _ (compatible x)

theorem component_value (x : Index I) : component x ≫ value x = forget x :=
  pullback.lift_fst _ _ _
theorem component_lift (x : Index I) :
    component x ≫ liftPoint x = terminal.from _ ≫ insert x :=
  pullback.lift_snd _ _ _

theorem natural (f : x ⟶ y) :
    onFibre f ≫ component y = component x ≫ onDerived f := by
  apply pullback.hom_ext
  · rw [Category.assoc,component_value,onFibre_forget,Category.assoc,onDerived_value,
      ← Category.assoc,component_value]
  rw [Category.assoc,component_lift,← Category.assoc (onFibre f),Category.assoc (component x),
    onDerived_lift,← Category.assoc (component x),component_lift,Category.assoc _ (insert x),
    onMiddle_insert]
  exact congrArg (· ≫ insert y) (Subsingleton.elim _ _)

def comparison (I : Theta.Cat) : fixedFibre I ⟶ derivedFibre I where
  app := component
  naturality _ _ f := natural f

theorem comparison_weak (x : Index I) (h : Fibrant x.base) :
    pointwise I ((comparison I).app x) ∧ ∃ s, Inverse ((comparison I).app x) s := by
  obtain ⟨_,a,b,c,d,e⟩ := resolved x.base x.points h (Presented.fibrantDiagrams I)
    (fixed_fibrant x.base x.points h)
  have r : component x = a :=
    pullback.hom_ext ((component_value x).trans b.symm) ((component_lift x).trans c.symm)
  change pointwise I (component x) ∧ ∃ s, Inverse (component x) s
  rw [r]
  exact ⟨d,e⟩

end Index
end
end WeakUnits.Geometry.Sites.InnerTuples
