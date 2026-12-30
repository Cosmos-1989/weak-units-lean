module
public import Geometry.StrictCollapseCategory
public import WeakUnits.FourDimensionalCollapse

@[expose] public section

/-! # The category of all factorizations through nondegenerate sections -/
namespace WeakUnits.Geometry.Subdivision.ReducedTests
open CategoryTheory
open Theta Theta.Site Theta.Collapse Theta.Dimension StrictTower
noncomputable section
variable {n : ℕ} {X : SetPre (theta n)} {x : (theta n).Obj} {a : X.obj x}
abbrev Arrow (p q : Decomposition X a) :=
  {f : (theta n).hom p.shape q.shape // p.Triangle q f}

instance reducedCategory : SmallCategory (Decomposition X a) where
  Hom := Arrow
  id p := ⟨(theta n).unit _,p.ident⟩
  comp f g := ⟨(theta n).mul f.val g.val,Decomposition.trans f.property g.property⟩
  id_comp f := Subtype.ext ((theta n).left f.val)
  comp_id f := Subtype.ext ((theta n).right f.val)
  assoc f g h := Subtype.ext ((theta n).assoc f.val g.val h.val)

def initial {p : Decomposition X a} (h : p.Initial) : Limits.IsInitial p :=
  Limits.IsInitial.ofUniqueHom (fun q => ⟨(h q).choose,(h q).choose_spec.1⟩)
    (fun q f => Subtype.ext ((h q).choose_spec.2 _ f.property))

theorem initial_iff (k : Effective X) (p : Decomposition X a) :
    Nonempty (Limits.IsInitial p) ↔ Split p.map := by
  rw [← Decomposition.initial_iff k p]
  refine ⟨?_,fun h => ⟨initial h⟩⟩
  rintro ⟨h⟩ q
  exact ⟨(h.to q).val,(h.to q).property,fun f v =>
    congrArg (fun t : p ⟶ q => t.val) (h.hom_ext ⟨f,v⟩ _)⟩

variable {V : Cartesian} (D : Description V n) {A : V.Obj} (b : V.Hom (D.shape x) A)

abbrev sectionOf : (D.tests.nerve A).obj x := b

def decode : StrictReductions.Factor D b ⥤ Decomposition (D.tests.nerve A) (sectionOf D b) where
  obj p := ⟨p.shape,D.decode p.map,p.label,on_generators ((D.generators_iff _).mp p.preserves),
    (congrArg (fun t => V.mul t p.label) (D.on_decode p.map)).trans p.comp⟩
  map {p q} f := ⟨D.decode f.val,(D.decode_mul p.map f.val).symm.trans
    (congrArg D.decode f.property.1),
    (congrArg (fun t => V.mul t q.label) (D.on_decode f.val)).trans f.property.2⟩
  map_id _ := Subtype.ext (D.decode_id _)
  map_comp f g := Subtype.ext (D.decode_mul f.val g.val)

def encode (k : Effective (D.tests.nerve A)) :
    Decomposition (D.tests.nerve A) (sectionOf D b) ⥤ StrictReductions.Factor D b where
  obj p := ⟨p.shape,D.on p.map,p.label,(D.nondegenerate_iff k _).mpr p.nd,p.comp⟩
  map {p _} f := ⟨D.on f.val,(D.on_mul p.map f.val).symm.trans
    (congrArg D.on f.property.1),f.property.2⟩
  map_id _ := Subtype.ext (D.on_id _)
  map_comp f g := Subtype.ext (D.on_mul f.val g.val)

end
end WeakUnits.Geometry.Subdivision.ReducedTests
