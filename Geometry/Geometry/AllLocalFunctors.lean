module
public import Geometry.SystemOnElements

@[expose] public section

/-! # Simplicial-set valued functors inverting every map of the category of elements -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections.Elements
open Theta.Bisimplex.Total.SimplexIndex
open Ordinary (RelFun Relative LocalizedInverses DiagramInverses Zigzag)
variable {S : Pasting.Simp}

local instance modelForAllLocalFunctors : ModelCategory SSet.{0} := model

def Inverts (F : Index S ⥤ SSet.{0}) : Prop :=
  ∀ {x y} (f : x ⟶ y), WeakEquivalence (F.map f)

def localFunctors (S : Pasting.Simp) : Relative.{1,0} where
  Obj := {F : Index S ⥤ SSet.{0} // Inverts F}
  Hom F G := F.val ⟶ G.val
  one F := 𝟙 F.val
  mul f g := f ≫ g
  left f := Category.id_comp f
  right f := Category.comp_id f
  assoc f g h := Category.assoc f g h
  weak f := ∀ x, WeakEquivalence (f.app x)

theorem functor_laws (S : Pasting.Simp) : Rezk.WeakLaws (localFunctors S) where
  compose {F G H f g} h k x := by
    have i := h x
    have j := k x
    exact inferInstanceAs (WeakEquivalence (f.app x ≫ g.app x))
  cancel {F G H f g} h k x := by
    have i := h x
    have j : WeakEquivalence (f.app x ≫ g.app x) := k x
    exact weakEquivalence_of_postcomp_of_fac (show f.app x ≫ g.app x = _ from rfl)

theorem functor_ids (S : Pasting.Simp) : Rezk.Kan.MG.Ids (localFunctors S) :=
  fun _ _ => inferInstanceAs (WeakEquivalence (𝟙 _))

theorem tested {K L : Pasting.Simp} {u : Pasting.Map K L} (w : Pasting.HEquiv u) :
    WeakEquivalence (arrow u) :=
  (weak_arrow u).mpr ((Pasting.weakMap_iff _).mpr (Pasting.KanTest.of_equiv w))

theorem resolved_test {K L : SSet.{0}} {u : K ⟶ L} (w : WeakEquivalence u) :
    Pasting.HEquiv (extract (Sites.Right.model.map u)) :=
  (Sites.Right.detects u).mpr ((Small.weak_iff u).mp ((weak u).mp w))

def display (S : Pasting.Simp) : RelFun (systems S) (localFunctors S) where
  obj D := ⟨asFunctor D.val,fun u => tested (D.property.localize (edge u))⟩
  map := transformation
  one _ := rfl
  mul _ _ := rfl
  weak _ h x := tested (h (cell x))

def replaceValues (S : Pasting.Simp) : RelFun (localFunctors S) (systems S) where
  obj F :=
    ⟨asValues (F.val ⋙ Sites.Right.model),⟨fun _ => Sites.Right.start_kan _,
      fun f => resolved_test (F.property (operatorMap f))⟩⟩
  map f := asChange (Functor.whiskerRight f Sites.Right.model)
  one F := change_ext fun x => congrArg extract (Sites.Right.model.map_id (F.val.obj (element x)))
  mul f g := change_ext fun x => congrArg extract
    (Sites.Right.model.map_comp (f.app (element x)) (g.app (element x)))
  weak _ h x := resolved_test (h (element x))

end Sections.Elements
end
end WeakUnits.Geometry.KanQuillen
