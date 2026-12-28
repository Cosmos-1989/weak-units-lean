module
public import Geometry.ZigzagOfDiagrams

@[expose] public section

/-! # Realizing a natural isomorphism by two pointwise inverse families -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Categories
open Ordinary (RelFun Relative Zigzag)
open scoped Simplicial
noncomputable section
variable {I : Theta.Cat} {P : ObjectProperty (Full I)}
    {J : Relative.{1,0}} {u v : RelFun J (models P)}

structure RealizedChange (u v : RelFun J (models P)) where
  forward : ∀ x : J.Obj, (u.obj x).obj ⟶ (v.obj x).obj
  backward : ∀ x : J.Obj, (v.obj x).obj ⟶ (u.obj x).obj
  inverse : ∀ x, Inverse (forward x) (backward x)
  natural : ∀ {x y} (p : J.Hom x y),
    component ((u.map p).hom ≫ forward y) = component (forward x ≫ (v.map p).hom)
  reverse : ∀ {x y} (p : J.Hom x y),
    component ((v.map p).hom ≫ backward y) = component (backward x ≫ (u.map p).hom)

def RealizedChange.ofIso (e : classesDiagram u ≅ classesDiagram v) : RealizedChange u v := by
  let f (x : J.Obj) := component_surjective (u.obj x).obj (v.obj x).obj (e.hom.app ⟨x⟩)
  let g (x : J.Obj) := component_surjective (v.obj x).obj (u.obj x).obj (e.inv.app ⟨x⟩)
  refine ⟨fun x => (f x).choose,fun x => (g x).choose,?_,?_,?_⟩
  · intro x
    constructor
    · rw [← compose_components,(f x).choose_spec,(g x).choose_spec]
      exact e.hom_inv_id_app ⟨x⟩
    rw [← compose_components,(f x).choose_spec,(g x).choose_spec]
    exact e.inv_hom_id_app ⟨x⟩
  · intro x y p
    rw [← compose_components,← compose_components,(f x).choose_spec,(f y).choose_spec]
    exact e.hom.naturality (X := ⟨x⟩) (Y := ⟨y⟩) p
  intro x y p
  rw [← compose_components,← compose_components,(g x).choose_spec,(g y).choose_spec]
  exact e.inv.naturality (X := ⟨x⟩) (Y := ⟨y⟩) p

theorem RealizedChange.pointwise (e : RealizedChange u v) (x : J.Obj) :
    Sites.pointwise I (e.forward x) ∧ Sites.pointwise I (e.backward x) :=
  ⟨(e.inverse x).pointwise, Inverse.pointwise ⟨(e.inverse x).2, (e.inverse x).1⟩⟩

end
end WeakUnits.Geometry.Sites
