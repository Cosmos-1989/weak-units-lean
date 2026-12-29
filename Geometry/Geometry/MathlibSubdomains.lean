module
public import Geometry.RealizedDiagrams
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import WeakUnits.HeightSubdomains

@[expose] public section

/-! # All subpresheaves of the nerve in Mathlib -/

namespace WeakUnits.Geometry
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
namespace FullComparison
open CategoryTheory Opposite Sites
variable {C D : Theta.Cat} {X : SetPre C} {Y : SetPre D} {V : Pre C} {R : Pre D}

def asFunctor (X : SetPre C) : (Sites.Shape C)ᵒᵖ ⥤ Type where
  obj x := X.obj x.unop
  map f := TypeCat.ofHom (X.res f.unop)
  map_id _ := by ext t; exact X.ident t
  map_comp f g := by ext t; exact (X.comp g.unop f.unop t).symm

def subdomains (X : SetPre C) : Part X ≃ Subfunctor (asFunctor X) where
  toFun a := {
    obj := fun x => {t | a.has (x := x.unop) t}
    map := fun i _ h => a.stable i.unop h }
  invFun a := {
    has := fun {x} t => t ∈ a.obj (op (show Sites.Shape C from x))
    stable := fun {x y} f _ h =>
      a.map (Quiver.Hom.op (show (show Sites.Shape C from x) ⟶ (show Sites.Shape C from y) from f)) h }
  left_inv _ := rfl
  right_inv _ := rfl

theorem sub_le {a b : Part X} : subdomains X a ≤ subdomains X b ↔ Below a b := by
  constructor
  · intro i t x h
    exact i (op (show Sites.Shape C from t)) h
  intro i _ x h
  exact i x h

def orderIso (F : Domains X V Y R) (s : Function.Surjective F.part) :
    Subfunctor (asFunctor X) ≃o Subfunctor (asFunctor Y) where
  toEquiv := (subdomains X).symm.trans
    ((Equiv.ofBijective F.part ⟨part_injective F,s⟩).trans (subdomains Y))
  map_rel_iff' := by
    intro a b
    obtain ⟨a,rfl⟩ := (subdomains X).surjective a
    obtain ⟨b,rfl⟩ := (subdomains X).surjective b
    change subdomains Y (F.part a) ≤ subdomains Y (F.part b) ↔ subdomains X a ≤ subdomains X b
    rw [sub_le,sub_le]
    exact ⟨fun i => F.reflect i,fun i => F.mono i⟩

end FullComparison
end
end WeakUnits.Geometry
