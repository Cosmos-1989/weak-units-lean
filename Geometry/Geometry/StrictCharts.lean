module
public import Geometry.DimensionLabels
public import WeakUnits.StrictLabelDimension
public import WeakUnits.TotalDimension

@[expose] public section

/-! # Subdivisions by strict functors and their active refinements -/
namespace WeakUnits.Geometry.Subdivision
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open ObjectProperty (homMk)
noncomputable section
variable {V : Cartesian} {n : ℕ} {D : Description V n} {A : V.Obj} {r : D.Principal A}

/-- The category before deleting the trivial subdivision. The two
equations on morphisms are equations of strict functors. -/
structure StrictChart (D : Description V n) {A : V.Obj} (r : D.Principal A) where
  shape : (theta n).Obj
  label : V.Hom (D.shape shape) A
  preserves : D.OnGenerators label
  over : V.mul (D.principal shape) label = r

namespace StrictChart

abbrev Arrows (p q : StrictChart D r) :=
  {f : V.Hom (D.shape p.shape) (D.shape q.shape) //
    V.mul (D.principal p.shape) f = D.principal q.shape ∧ V.mul f q.label = p.label}

instance : SmallCategory (StrictChart D r) where
  Hom := Arrows
  id p := ⟨V.one _,V.right _,V.left _⟩
  comp {p q t} f g := ⟨V.mul f.val g.val,
    by rw [← V.assoc,f.property.1,g.property.1],
    by rw [V.assoc,g.property.2,f.property.2]⟩
  id_comp f := Subtype.ext (V.left f.val)
  comp_id f := Subtype.ext (V.right f.val)
  assoc f g u := Subtype.ext (V.assoc f.val g.val u.val)

abbrev token (D : Description V n) (r : D.Principal A) :
    (D.tests.nerve A).obj (topGlobe n).obj := r

def read (D : Description V n) (r : D.Principal A) :
    StrictChart D r ⥤ Labelled (D.tests.nerve A) (token D r) where
  obj p := ⟨⟨p.shape,p.label,Dimension.on_generators ((D.generators_iff p.label).mp
    p.preserves),p.over⟩⟩
  map {_ q} f := ⟨D.decode f.val,(D.decoded_active _).mpr f.property.1,
    (congrArg (fun u => V.mul u q.label) (D.on_decode f.val)).trans f.property.2⟩
  map_id _ := Subtype.ext (D.decode_id _)
  map_comp f g := Subtype.ext (D.decode_mul f.val g.val)

def lift (k : Dimension.Effective (D.tests.nerve A)) (r : D.Principal A) :
    Labelled (D.tests.nerve A) (token D r) ⥤ StrictChart D r where
  obj p := ⟨p.data.shape,p.data.label,(D.nondegenerate_iff k _).mpr p.data.nd,p.data.over⟩
  map f := ⟨D.on f.val,(D.active_iff_principal _).mp f.property.1,f.property.2⟩
  map_id _ := Subtype.ext (D.on_id _)
  map_comp f g := Subtype.ext (D.on_mul f.val g.val)

theorem unital {C : Type} [SmallCategory C] {x y : C} {f g : x ⟶ y} (e : f = g) :
    f = 𝟙 x ≫ g ≫ 𝟙 y := by rw [Category.id_comp,Category.comp_id,e]

/-- No thinness or rigidity assumption on the fibres is needed. -/
def comparison (k : Dimension.Effective (D.tests.nerve A)) (r : D.Principal A) :
    IsoCat (StrictChart D r) (Labelled (D.tests.nerve A) (token D r)) where
  functor := read D r
  inverse := lift k r
  unit_eq := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    unital (Subtype.ext (D.on_decode f.val).symm)
  counit_eq := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    unital (Subtype.ext (D.decode_on f.val))

def proper (D : Description V n) (r : D.Principal A) :
    ObjectProperty (StrictChart D r) := fun p => ¬ (Support.thetaSystem n).globe p.shape

abbrev Proper (D : Description V n) (r : D.Principal A) := (proper D r).FullSubcategory

def readProper (D : Description V n) (r : D.Principal A) :
    Proper D r ⥤ Labelled.Punctured (D.tests.nerve A) (token D r) where
  obj p := ⟨(read D r).obj p.obj,p.property⟩
  map f := homMk ((read D r).map f.hom)
  map_id _ := ObjectProperty.hom_ext _ ((read D r).map_id _)
  map_comp f g := ObjectProperty.hom_ext _ ((read D r).map_comp f.hom g.hom)

def liftProper (k : Dimension.Effective (D.tests.nerve A)) (r : D.Principal A) :
    Labelled.Punctured (D.tests.nerve A) (token D r) ⥤ Proper D r where
  obj p := ⟨(lift k r).obj p.obj,p.property⟩
  map f := homMk ((lift k r).map f.hom)
  map_id _ := ObjectProperty.hom_ext _ ((lift k r).map_id _)
  map_comp f g := ObjectProperty.hom_ext _ ((lift k r).map_comp f.hom g.hom)

def properComparison (k : Dimension.Effective (D.tests.nerve A)) (r : D.Principal A) :
    IsoCat (Proper D r) (Labelled.Punctured (D.tests.nerve A) (token D r)) where
  functor := readProper D r
  inverse := liftProper k r
  unit_eq := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    unital (ObjectProperty.hom_ext _ (Subtype.ext (D.on_decode f.hom.val).symm))
  counit_eq := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    unital (ObjectProperty.hom_ext _ (Subtype.ext (D.decode_on f.hom.val)))

theorem height (k : Dimension.Effective (D.tests.nerve A)) (p : StrictChart D r) :
    D.HasDimension r (Dimension.heightOf n p.shape) := by
  apply (D.has_dimension_iff r (topGlobe n).globe _).mpr
  let u := (read D r).obj p
  exact (congrArg (Dimension.degree (D.tests.nerve A)) u.data.over.symm).trans
    (Dimension.principal k _ u.data.nd)

theorem refinement {p q : StrictChart D r} (f : p ⟶ q) : D.OnGenerators f.val := by
  have t : Dimension.Effective (D.tests.nerve (D.shape q.shape)) :=
    Dimension.Effective.pull (Dimension.representable q.shape) (D.represented q.shape).symm
  apply (D.nondegenerate_iff t _).mpr
  rw [← D.on_decode f.val,← D.represented_on]
  exact Fibre.nd_image _ _ (Dimension.on_generators (Labelled.shape_nd ((read D r).map f)))

end StrictChart

end
end WeakUnits.Geometry.Subdivision
