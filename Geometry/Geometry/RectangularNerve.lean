module
public import Geometry.RestrictionIsofibration
public import WeakUnits.ParametricExtension

@[expose] public section

/-! # The bisimplicial nerve with invertible vertical edges -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

variable {X Y : SSet.{u}}

def stationary (i : Fin (m+1)) (n : ℕ) : Delta n m := (Delta.drop n).comp (Delta.point i)

/-- A grid of simplices, contravariant in a common parameter.
Every purely vertical edge represents an isomorphism. -/
structure Grid (X : SSet.{u}) (m n : ℕ) where
  app : ∀ {k}, Delta k m → Delta k n → X _⦋k⦌
  nat : ∀ {k l} (d : Delta k l) (a : Delta l m) (b : Delta l n),
    cut X d (app a b) = app (d.comp a) (d.comp b)
  inv : ∀ (i : Fin (m+1)) (b : Delta 1 n), IsoEdge (X := X) (app (stationary i 1) b)

namespace Grid

theorem ext {f g : Grid X m n}
    (h : ∀ {k} (a : Delta k m) (b : Delta k n), f.app a b = g.app a b) : f = g := by
  cases f
  cases g
  congr
  exact funext fun k => funext fun a => funext fun b => h a b

def pull (f : Grid X m n) (a : Delta k m) (b : Delta l n) : Grid X k l where
  app x y := f.app (x.comp a) (y.comp b)
  nat d x y := f.nat d (x.comp a) (y.comp b)
  inv i y := f.inv (a.app i) (y.comp b)

def push (f : Grid X m n) (p : X ⟶ Y) : Grid Y m n where
  app a b := p.app _ (f.app a b)
  nat d a b := (cut_map p d _).symm.trans (congrArg (p.app _) (f.nat d a b))
  inv i b := (f.inv i b).map p

end Grid

def nerve (X : SSet.{u}) : Space.{u} 1 where
  pt p n := Grid X p.1 n
  res a b f := f.pull a.1 b
  ident _ := Grid.ext fun _ _ => rfl
  comp _ _ _ _ _ := Grid.ext fun _ _ => rfl

def map (f : X ⟶ Y) : Tamsamani.Hom (nerve X) (nerve Y) :=
  ⟨fun t => t.push f,fun _ _ _ => Grid.ext fun _ _ => rfl⟩

theorem map_comp {Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) = (map f).comp (map g) := Tamsamani.Hom.ext fun _ => Grid.ext fun _ _ => rfl

theorem map_id (X : SSet.{u}) : map (𝟙 X) = .id _ :=
  Tamsamani.Hom.ext fun _ => Grid.ext fun _ _ => rfl

end
end WeakUnits.Geometry.Rectangular
