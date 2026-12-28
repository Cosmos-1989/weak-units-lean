module
public import Geometry.SelectedComponents
public import WeakUnits.BoundaryIsomorphism

@[expose] public section

/-! # Changing universes commutes with selection by components -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]

open Tamsamani (atVertex)
open Select (Test)
namespace Selected
variable {X Y : Tamsamani.Space.{0} 0} (P : Test X) (Q : Test Y)
open TupleFrame (enlarge enter leave)
open Select (part)

def down : Tamsamani.Hom (part (raise P)).obj (part P).obj where
  app z := ⟨z.val.down,z.property⟩
  nat _ _ _ := rfl

def up : Tamsamani.Hom (part P).obj (part (raise P)).obj where
  app z := ⟨⟨z.val⟩,z.property⟩
  nat _ _ _ := rfl

theorem down_equiv : Invertible (down P) := ⟨up P,.refl _,.refl _⟩

theorem up_equiv : Invertible (up P) := ⟨down P,.refl _,.refl _⟩

def act (f : Tamsamani.Hom (part P).obj (part Q).obj) :
    Tamsamani.Hom (part (raise P)).obj (part (raise Q)).obj :=
  ((down P).comp f).comp (up Q)

theorem act_equiv {f : Tamsamani.Hom (part P).obj (part Q).obj} (h : Invertible f) :
    Invertible (act P Q f) :=
  ((down_equiv P).comp h).comp (up_equiv Q)

def change (f : Tamsamani.Hom (part P).obj (part Q).obj)
    (g : Tamsamani.Hom (part Q).obj (part P).obj) (l : f.comp g = Tamsamani.Hom.id _)
    (r : g.comp f = Tamsamani.Hom.id _) : (sub (raise P) : SSet) ≅ (sub (raise Q) : SSet) where
  hom := Large.induced (act P Q f)
  inv := Large.induced (act Q P g)
  hom_inv_id := congrArg (fun d => Large.induced (act P P d)) l
  inv_hom_id := congrArg (fun d => Large.induced (act Q Q d)) r

end Selected
end
end WeakUnits.Geometry.Localization
