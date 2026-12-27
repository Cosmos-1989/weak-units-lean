module
public import Geometry.ProductCoordinates
public import WeakUnits.TupleModel

@[expose] public section

/-! # The spatially constant models are naturally isomorphic to sets in degree zero -/

namespace WeakUnits.Geometry.Multi
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
variable {n : ℕ}

open Tamsamani

open Tamsamani.Recursive.Essential (Tuples T tuples_iff DK tupleSets)
open Tamsamani.Recursive (IsSet)
variable {A B D : Rows n} {X Y Z : Space.{0} n}

def atZero (X : Space.{0} n) : Rows n where
  obj i := X.pt i.unop 0
  map f := ↾fun x => X.res f.unop (Delta.ident 0) x
  map_id _ := by
    apply ConcreteCategory.hom_ext
    exact X.ident
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    exact fun x => (X.comp g.unop f.unop (Delta.ident 0) (Delta.ident 0) x).symm

def onZero (f : Hom X Y) : atZero X ⟶ atZero Y where
  app _ := ↾fun x => f.app x
  naturality _ _ a := by
    apply ConcreteCategory.hom_ext
    exact f.nat a.unop (Delta.ident _)

def expand (A : Rows n) : Space.{0} n where
  pt p _ := A.obj (op p)
  res a _ x := A.map (Quiver.Hom.op a) x
  ident {p _} x := ConcreteCategory.congr_hom (A.map_id (op p)) x
  comp a b _ _ x :=
    ConcreteCategory.congr_hom (A.map_comp (Quiver.Hom.op b) (Quiver.Hom.op a)).symm x

def expandMap (f : A ⟶ B) : Hom (expand A) (expand B) where
  app {p _} x := f.app (op p) x
  nat a _ x := ConcreteCategory.congr_hom (f.naturality (Quiver.Hom.op a)) x

theorem expand_id (A : Rows n) : expandMap (𝟙 A) = Hom.id _ := rfl
theorem expand_comp (f : A ⟶ B) (g : B ⟶ D) :
    expandMap (f ≫ g) = (expandMap f).comp (expandMap g) := rfl

theorem atZero_expand (A : Rows n) : atZero (expand A) = A := rfl

def includeZero (X : Space.{0} n) : Hom (expand (atZero X)) X where
  app {p k} x := X.res (Op.ident p) (Delta.drop k) x
  nat {p q k l} a t x := by
    change X.pt q 0 at x
    change X.res (Op.ident p) (Delta.drop k) (X.res a (Delta.ident 0) x) =
      X.res a t (X.res (Op.ident q) (Delta.drop l) x)
    rw [X.comp,X.comp,Op.id_comp,Op.comp_id,Delta.comp_id,Delta.comp_drop]

theorem include_natural (f : Hom X Y) :
    (includeZero X).comp f = (expandMap (onZero f)).comp (includeZero Y) :=
  Hom.ext fun x => f.nat _ _ x

theorem include_iso (h : IsSet X) : Transfer.Iso (includeZero X) := by
  intro p k
  let g : X.pt p k → X.pt p 0 := X.res (Op.ident p) (Delta.point 0)
  have l (x : X.pt p 0) : g ((includeZero X).app (p := p) (k := k) x) = x := by
    change X.res _ _ (X.res _ _ x) = x
    rw [X.comp,Op.id_comp,Delta.comp_drop,← Delta.to_zero (Delta.ident 0)]
    exact X.ident x
  have r (x : X.pt p k) : (includeZero X).app (p := p) (k := k) (g x) = x := by
    change X.res _ _ (X.res _ _ x) = x
    rw [X.comp,Op.id_comp]
    exact (h x _ (Delta.ident k)).trans (X.ident _)
  exact ⟨fun x y e => (l x).symm.trans ((congrArg g e).trans (l y)),fun y => ⟨g y,r y⟩⟩

end
end WeakUnits.Geometry.Multi
