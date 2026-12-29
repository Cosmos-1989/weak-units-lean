module
public import Geometry.CartesianTower
public import Geometry.StrictSetSite
public import WeakUnits.RepresentableTests

@[expose] public section

/-! # A restricted Yoneda equivalence with the full strict Segal subcategory -/
namespace WeakUnits.Geometry.Unital
open CategoryTheory Limits Categories Opposite
open Theta Theta.Site StrictTower Sites.CollapseQuotient
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ}

variable {C : Theta.Cat}

def maps (K L : Presheaves C) : (K ⟶ L) ≃ NatMap (data K) (data L) where
  toFun f := {
    app := fun {_} s => f.app _ s
    natural := fun {x y} u s =>
      ConcreteCategory.congr_hom (f.naturality
        (Quiver.Hom.op (show (show Sites.Shape C from x) ⟶ y from u))) s }
  invFun p := {
    app := fun _ => TypeCat.ofHom fun s => p.app s
    naturality := fun _ _ u => by ext s; exact p.natural u.unop s }
  left_inv f := by ext; rfl
  right_inv p := rfl

def comparisonIso {K L : Presheaves C} (e : SetIso (data K) (data L)) : K ≅ L where
  hom := (maps K L).symm e.to
  inv := (maps L K).symm e.inv
  hom_inv_id := by ext _ s; exact e.left s
  inv_hom_id := by ext _ s; exact e.right s

def shapes (P : Tests V n) : Sites.Shape (theta n) ⥤ Base V where
  obj x := ⟨P.shape x⟩
  map u := P.on u
  map_id x := P.ident x
  map_comp f g := P.comp f g

def view (P : Tests V n) : Base V ⥤ Presheaves (theta n) where
  obj X := {
    obj := fun x => (P.nerve X.val).obj x.unop
    map := fun f => TypeCat.ofHom ((P.nerve X.val).res f.unop)
    map_id := fun _ => by ext a; exact (P.nerve X.val).ident a
    map_comp := fun f g => by ext a; exact ((P.nerve X.val).comp g.unop f.unop a).symm }
  map f := (maps _ _).symm (P.map f)
  map_id X := by ext x a; exact V.right a
  map_comp f g := by ext x a; exact (V.assoc a f g).symm

variable {P : Tests V n} (h : P.Dense)

def nerve : Base V ⥤ Models n :=
  (Sites.CollapseQuotient.strict _).lift (view P)
    fun X => (criterion _ _).mpr (h.strict X.val)

theorem equivalence : (nerve h).IsEquivalence where
  faithful := by
    refine ⟨?_⟩
    intro X Y f g e
    exact h.faithful (congrArg (fun k : (nerve h).obj X ⟶ (nerve h).obj Y =>
      maps ((view P).obj X) ((view P).obj Y) k.hom) e)
  full := by
    refine ⟨?_⟩
    intro X Y g
    obtain ⟨f,p⟩ := h.full (maps _ _ g.hom)
    exact ⟨f,by ext1; exact (maps _ _).injective p⟩
  essSurj := by
    refine ⟨?_⟩
    intro K
    obtain ⟨X,⟨e⟩⟩ := h.presents _ ((criterion _ _).mp K.property)
    exact ⟨⟨X⟩,⟨ObjectProperty.isoMk _ (comparisonIso (K := (view P).obj ⟨X⟩)
      (L := K.obj) e.symm)⟩⟩

end
end WeakUnits.Geometry.Unital
