module
public import Geometry.SmallHomotopies
public import Geometry.SiteTargets
public import WeakUnits.FunctionComplex

@[expose] public section

/-! # The small function complex represents simplicial families -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Small
open SSet MonoidalCategory
variable {K L M : SSet.{0}} {X Y Z : Pasting.Simp}

open Pasting (functions Arrow)
open Theta (times)
variable {P Q : SSet.{0}}

def rebuild (a : Pasting.Map (fromSet K) (fromSet L)) : K ⟶ L :=
  (counit K).inv ≫ arrow a ≫ (counit L).hom

def maps (K L : SSet.{0}) : Pasting.Map (fromSet K) (fromSet L) ≃ (K ⟶ L) where
  toFun := rebuild
  invFun := extract
  left_inv _ := rfl
  right_inv _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

def applyFamily (p : Pasting.Map Z (functions X Y)) : Pasting.Map (times X Z) Y where
  app x := (p.app x.2).app (x.1,Arrow.ident _)
  natural {m n} u x :=
    (congrArg (fun z : (functions X Y).obj m => z.app (m := m) (X.act u x.1,Arrow.ident m))
      (p.natural u x.2)).trans ((p.app x.2).natural u (x.1,Arrow.ident n))

def formFamily (p : Pasting.Map (times X Z) Y) : Pasting.Map Z (functions X Y) where
  app z :=
    { app := fun x => p.app (x.1,Z.act x.2 z)
      natural := fun u x => (congrArg (fun w => p.app (X.act u x.1,w))
        (Z.comp u x.2 z).symm).trans (p.natural u (x.1,Z.act x.2 z)) }
  natural u z := Pasting.Map.ext fun x => congrArg (fun w => p.app (x.1,w)) (Z.comp x.2 u z)

def families (X Y Z : Pasting.Simp) :
    Pasting.Map Z (functions X Y) ≃ Pasting.Map (times X Z) Y where
  toFun := applyFamily
  invFun := formFamily
  left_inv p := Pasting.Map.ext fun z => Pasting.Map.ext fun {m} x =>
    congrArg (fun t : (functions X Y).obj m => t.app (m := m) (x.1,Arrow.ident m))
      (p.natural x.2 z)
  right_inv p := Pasting.Map.ext fun x => congrArg (fun z => p.app (x.1,z)) (Z.ident x.2)

abbrev Mapping (K L : SSet.{0}) := diagram (functions (fromSet K) (fromSet L))

def represent (K L P : SSet.{0}) : (P ⟶ Mapping K L) ≃ (K ⊗ P ⟶ L) :=
  ((maps P (Mapping K L)).symm.trans (families _ _ _)).trans (maps (K ⊗ P) L)

def restrict (f : K ⟶ L) (M : SSet.{0}) : Mapping L M ⟶ Mapping K M :=
  arrow (Pasting.Functions.pre (extract f) (fromSet M))

theorem parameter (f : P ⟶ Mapping K L) (a : Q ⟶ P) :
    represent K L Q (a ≫ f) = K ◁ a ≫ represent K L P f := rfl

theorem precompose (f : P ⟶ Mapping L M) (a : K ⟶ L) :
    represent K M P (f ≫ restrict a M) = a ▷ P ≫ represent L M P f := rfl

end Small
end
end WeakUnits.Geometry
