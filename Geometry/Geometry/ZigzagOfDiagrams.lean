module
public import Geometry.PresheafComponents
public import Geometry.PresheafModels

@[expose] public section

/-! # From global zigzags to natural isomorphisms of presheaf homotopy classes -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Categories
open Ordinary (RelFun Relative Zigzag)
open scoped Simplicial
noncomputable section
variable {I : Theta.Cat} {P : ObjectProperty (Full I)}
    {J : Relative.{1,0}} {u v : RelFun J (models P)}

def underlyingDiagram (u : RelFun J (models P)) : Base J ⥤ Full I where
  obj x := (u.obj x.val).obj
  map f := (u.map f).hom
  map_id x := congrArg (fun g => g.hom) (u.one x.val)
  map_comp f g := congrArg (fun h => h.hom) (u.mul f g)

abbrev classesDiagram (u : RelFun J (models P)) :=
  underlyingDiagram u ⋙ project I

def underlyingChange (e : Ordinary.Change u v) : underlyingDiagram u ⟶ underlyingDiagram v where
  app x := (e.val x.val).hom
  naturality _ _ f := congrArg (fun h => h.hom) (e.natural f)

theorem iso_of_change (k : ∀ A, P A → Fibrant A) (e : Ordinary.Change u v) :
    Nonempty (classesDiagram u ≅ classesDiagram v) := by
  let p := Functor.whiskerRight (underlyingChange e) (project I)
  have h (x : Base J) : IsIso (p.app x) :=
    (invertible (e.val x.val).hom (k _ (u.obj x.val).property)
      (k _ (v.obj x.val).property)).mp (e.weak x.val)
  let _ : IsIso p := NatIso.isIso_of_isIso_app _
  exact ⟨asIso p⟩

theorem iso_of_zigzag (k : ∀ A, P A → Fibrant A) (z : Zigzag u v) :
    Nonempty (classesDiagram u ≅ classesDiagram v) := by
  induction z with
  | step e => exact iso_of_change k e
  | refl f => exact ⟨Iso.refl _⟩
  | rev _ h => exact ⟨h.some.symm⟩
  | join _ _ h l => exact ⟨h.some.trans l.some⟩

end
end WeakUnits.Geometry.Sites
