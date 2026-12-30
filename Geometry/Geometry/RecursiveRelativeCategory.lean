module
public import Geometry.RecursiveSets

@[expose] public section

/-! # Natural transformations with the ordinary and local equivalence tests -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace RecursiveModel
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan (RelativeIso)
open Spine

open OrdinaryShadow (shadow action onHom)

def equivalent (n : ℕ) : MorphismProperty (Stage n) := fun X _ f =>
  let g := (encode n).map f
  (action g).EssSurj ∧
    ∀ x y : shadow ((encode n).obj X), maps n (onHom g x y).hom

/-- At a successor, take the full category of simplicial objects
with discrete degree zero satisfying the categorical Segal condition.
The arrows are natural transformations. -/
def successor (n : ℕ) : Relative.{1,0} where
  toCategory := Categories.read (Stage n)
  weak f := equivalent n f

theorem detects {X Y : Stage n} (f : X ⟶ Y) :
    maps (n+1) ((encode n).map f).hom ↔ equivalent n f :=
  OrdinaryShadow.criterion _

def embed (n : ℕ) : RelFun (successor n) (rowModels (n+1)) where
  obj := (encode n).obj
  map f := (encode n).map f
  one X := (encode n).map_id X
  mul f g := (encode n).map_comp f g
  weak f w := (detects f).mpr w

theorem embed_iso (n : ℕ) : RelativeIso (embed n) where
  injective := (CategoryTheory.Functor.IsIso.bijective_obj (F := encode n)).injective
  surjective := (CategoryTheory.Functor.IsIso.bijective_obj (F := encode n)).surjective
  faithful {_ _ _ _} h := (encode n).map_injective h
  full {_ _} f := (encode n).map_surjective f
  reflects f w := (detects f).mp w

def category (n : ℕ) : Relative.{1,0} :=
  match n with
  | Nat.zero => sets
  | Nat.succ n => successor n

def flattening (n : ℕ) : RelFun (category n) (rowModels n) :=
  match n with
  | Nat.zero => embedSets
  | Nat.succ n => embed n

theorem flattening_iso (n : ℕ) : RelativeIso (flattening n) :=
  match n with
  | Nat.zero => sets_iso
  | Nat.succ n => embed_iso n

end RecursiveModel
end
end WeakUnits.Geometry.Multi.Iteration
