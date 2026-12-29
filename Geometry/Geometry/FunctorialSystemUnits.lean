module
public import Geometry.AllLocalFunctors

@[expose] public section

/-! # Natural comparison with objectwise Kan replacement on both categories -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections.Elements
open Theta.Bisimplex.Total.SimplexIndex
open Ordinary (RelFun Relative LocalizedInverses DiagramInverses Zigzag)
variable {S : Pasting.Simp}

local instance modelForFunctorialSystemUnits : ModelCategory SSet.{0} := model
open Sites.Right (start_weak)

def stepSystem (D : Values S) : Change D (asValues (asFunctor D ⋙ Sites.Right.model)) where
  val x := Pasting.Shape.unit (D.obj x)
  natural u t := congrArg (fun p => Pasting.Map.app p t)
    (Pasting.Shape.natural (D.res u)).symm

def systemUnit (S : Pasting.Simp) :
    Ordinary.Change (.identity (systems S)) ((display S).follow (replaceValues S)) where
  val D := stepSystem D.val
  weak D x := Pasting.KanTest.detect (Pasting.Shape.tested _) (D.property.kan x)
    (Pasting.Shape.kan _)
  natural f := change_ext fun x => (Pasting.Shape.natural (f.val x)).symm

theorem back {x y : Index S} (f : x ⟶ y) : operatorMap (edge f) = f := by
  apply CategoryTheory.Functor.Elements.Hom.ext
  exact congrArg Quiver.Hom.op (simplexHom_operator f.hom.unop)

def stepFunctor (F : Index S ⥤ SSet.{0}) :
    F ⟶ asFunctor (asValues (F ⋙ Sites.Right.model)) where
  app x := Sites.Right.start.app (F.obj x)
  naturality x y f := by
    change F.map f ≫ Sites.Right.start.app (F.obj y) = Sites.Right.start.app (F.obj x) ≫
      Sites.Right.model.map (F.map (operatorMap (edge f)))
    rw [back]
    exact Sites.Right.start.naturality (F.map f)

def functorUnit (S : Pasting.Simp) :
    Ordinary.Change (.identity (localFunctors S)) ((replaceValues S).follow (display S)) where
  val F := stepFunctor F.val
  weak F x := (weak _).mpr ((Small.weak_iff _).mpr (start_weak (F.val.obj x)))
  natural f := NatTrans.ext (funext fun x => Sites.Right.start.naturality (f.app x))

theorem functor_diagrams (S : Pasting.Simp) : DiagramInverses (display S) (replaceValues S) :=
  ⟨fun _ u => (Zigzag.step (systemUnit S)).pre u,.step (functorUnit S)⟩

end Sections.Elements
end
end WeakUnits.Geometry.KanQuillen
