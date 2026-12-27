module
public import Geometry.MappingResults
public import WeakUnits.FixedSegalMap
public import Mathlib.AlgebraicTopology.Quasicategory.StrictSegal
public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory

@[expose] public section

/-! # The horizontal simplicial set of components of the fixed-vertex fibres -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace Ho
variable {m n k : ℕ} {X Y Z : Space.{1} 1}
open Large (simplex delta)

abbrev horizontal (X : Space.{1} 1) : SSet.{1} :=
  write X ⋙ (CategoryTheory.evaluation _ _).obj (op ⦋0⦌)

def horizontalMap (f : Tamsamani.Hom X Y) : horizontal X ⟶ horizontal Y :=
  Functor.whiskerRight (induced f) _

abbrev classes (X : Space.{1} 1) := horizontal (D X)

def onClasses (f : Tamsamani.Hom X Y) : classes X ⟶ classes Y := horizontalMap (mapD f)

theorem onClasses_id (X : Space.{1} 1) : onClasses (Tamsamani.Hom.id X) = 𝟙 _ := by
  unfold onClasses
  rw [mapD_id]
  rfl

theorem onClasses_comp (f : Tamsamani.Hom X Y) (g : Tamsamani.Hom Y Z) :
    onClasses (f.comp g) = onClasses f ≫ onClasses g := by
  unfold onClasses
  rw [mapD_comp]
  rfl

theorem src (x : One.Cells X 1) : (classes X).δ 1 x = One.res (Delta.point 0) x := by
  change (classes X).map (SimplexCategory.δ 1).op x = _
  rw [SimplexCategory.δ_one_eq_const]
  rfl

theorem tgt (x : One.Cells X 1) : (classes X).δ 0 x = One.res (Delta.point 1) x := by
  change (classes X).map (SimplexCategory.δ 0).op x = _
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

theorem step (i : Fin m) : delta (SimplexCategory.mkOfSucc i) = One.step i := by
  apply Delta.ext
  intro j
  fin_cases j <;> rfl

theorem spine_vertex (x : One.Cells X m) (i : Fin (m+1)) :
    ((classes X).spine m x).vertex i = One.res (Delta.point i) x := rfl

theorem spine_arrow (x : One.Cells X m) (i : Fin m) :
    ((classes X).spine m x).arrow i = One.res (One.step i) x := by
  change One.res (delta (SimplexCategory.mkOfSucc i)) x = _
  rw [step]

def pathTuple (p : (classes X).Path m) : Tuple X m := fun i => One.obj X (p.vertex i)

theorem on_tuple (x : One.Cells X m) :
    pathTuple (X := X) ((classes X).spine m x) = One.vertices x := rfl

theorem matching (p : (classes X).Path m) (i : Fin m) :
    One.vertices (X := X) (p.arrow i) = pathTuple (X := X) p ∘ (One.step i).app := by
  funext j
  fin_cases j
  · exact congrArg (One.obj X) ((src (X := X) _).symm.trans (SSet.Path.arrow_src p i))
  exact congrArg (One.obj X) ((tgt (X := X) _).symm.trans (SSet.Path.arrow_tgt p i))


theorem strict_segal (d : CSS.Complete X) : (classes X).IsStrictSegal := by
  constructor
  intro m
  have lift (p : (classes X).Path m) :
      ∃ x : One.Cells X m, (classes X).spine m x = p ∧
        ∀ z : One.Cells X m, (classes X).spine m z = p → z = x := by
    obtain ⟨x,hx,hy,u⟩ := MG.FixedSpine.strict d (pathTuple (X := X) p) p.arrow
      (matching (X := X) p)
    refine ⟨x,SSet.Path.ext ?_ ?_,?_⟩
    · funext i
      exact (One.objects X).1 (congrFun hx i)
    · funext i
      exact (spine_arrow x i).trans (hy i)
    intro z e
    apply u z
    · exact congrArg (pathTuple (X := X)) e
    intro i
    exact (spine_arrow z i).symm.trans (SSet.Path.congr_arrow e i)
  refine ⟨?_,fun p => ⟨_,(lift p).choose_spec.1⟩⟩
  intro x y e
  obtain ⟨z,_,u⟩ := lift ((classes X).spine m y)
  exact (u x e).trans (u y rfl).symm

theorem quasi (d : CSS.Complete X) : (classes X).Quasicategory := by
  let := strict_segal d
  infer_instance

end Ho
end
end WeakUnits.Geometry.Bisimplicial
