module
public import Geometry.SiteNerveResolution

@[expose] public section

/-! # Ordinary left extension computes the derived functor on quasicategories -/
namespace WeakUnits.Geometry.Sites.SiteKan.Quasi
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Categories (Base)
open WeakUnits.Geometry.Localization (quasi quasiUnit inducedQuasi)
open WeakUnits.Geometry.Localization.Derived (Preserves descend raw)
open scoped WeakUnits.Geometry.Sites.PureAmbient
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W)
def extend (W : Wide C) : Base (presheaves W) ⥤ Base (fullSite C) where
  obj x := ⟨(Extension.standard W).obj x.val⟩
  map f := (Extension.standard W).map f
  map_id x := (Extension.standard W).map_id x.val
  map_comp f g := (Extension.standard W).map_comp f g

def underlying (W : Wide C) : Base (fullSite C) ⥤ Base (presheaves W) where
  obj x := ⟨(Left.forget W).obj x.val⟩
  map f := (Left.forget W).map f
  map_id x := (Left.forget W).map_id x.val
  map_comp f g := (Left.forget W).map_comp f g

theorem extends_weak (R : Forms W) : Preserves (extend W) :=
  fun {_ _} _ h => (pointwise_test _).mpr (Extension.on_standard R ((weak_iff _).mpr h))

theorem forgets_weak (W : Wide C) : Preserves (underlying W) :=
  fun {_ _} _ h x => h ((inclusion W).op.obj x)

def lan (R : Forms W) : quasi (presheaves W) ⟶ quasi (fullSite C) :=
  descend _ (extends_weak R)

def forget (W : Wide C) : quasi (fullSite C) ⟶ quasi (presheaves W) :=
  descend _ (forgets_weak W)

theorem lan_derived (R : Forms W) : Geometry.Localization.Derived.Left (extend W) (lan R) :=
  Geometry.Localization.Derived.left _ (extends_weak R)

theorem forget_derived (W : Wide C) : Geometry.Localization.Derived.Left (underlying W) (forget W) :=
  Geometry.Localization.Derived.left _ (forgets_weak W)

end
end WeakUnits.Geometry.Sites.SiteKan.Quasi
