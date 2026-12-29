module
public import Geometry.ModelPresentations
public import Geometry.SkeletonRightKan
public import WeakUnits.DiagonalRoute

@[expose] public section

/-! # Restriction and full right Kan extension as Mathlib functors between simplicial presheaf categories -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open scoped Simplicial
noncomputable section
variable {C D : Theta.Cat} {V : Wide D} {W : Wide C}
  (I : Index V W) {X Y : Full C} {U Z : Full D}

abbrev functor (F : Theta.Fun D C) := Skeleton.functor F

abbrev pull (F : Theta.Fun D C) : Full C ⥤ Full D :=
  (Functor.whiskeringLeft _ _ SSet.{0}).obj (functor F).op

theorem right_id (A : Pre D) : I.rightMap (Transform.id A) = Transform.id (I.rightObj A) :=
  Index.full_unique (F := I) (I.eval_natural _)

def push : Full D ⥤ Full C where
  obj B := simplicial (I.rightObj (read B))
  map f := transform (I.rightMap (readMap f))
  map_id B := congrArg transform (right_id I (read B))
  map_comp f g := congrArg transform (I.right_comp (readMap f) (readMap g))

theorem read_pull (F : Theta.Fun D C) (A : Full C) :
    read ((pull F).obj A) = (read A).pull F := rfl

theorem pulled (F : Theta.Fun D C) (a : X ⟶ Y) :
    readMap ((pull F).map a) = (readMap a).pull F := rfl

def counit : push I ⋙ pull I.toFun ⟶ 𝟭 (Full D) where
  app B := maps _ _ (I.eval (read B))
  naturality _ _ f := read_injective (I.eval_natural (readMap f))

def lift (f : (pull I.toFun).obj X ⟶ U) : X ⟶ (push I).obj U :=
  maps _ _ (Index.fullLift (F := I) (X := read X) (readMap f))

theorem triangle (f : (pull I.toFun).obj X ⟶ U) :
    (pull I.toFun).map (lift I f) ≫ (counit I).app U = f :=
  read_injective (Index.full_lift (F := I) (X := read X) (readMap f))

theorem unique {g l : X ⟶ (push I).obj U}
    (e : (pull I.toFun).map g ≫ (counit I).app U =
      (pull I.toFun).map l ≫ (counit I).app U) : g = l :=
  read_injective (Index.full_unique (F := I) (A := read U) (congrArg readMap e))

end
end WeakUnits.Geometry.Sites.Rectangular
