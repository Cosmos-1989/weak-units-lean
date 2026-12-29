module
public import Geometry.StrictThreePasting
public import WeakUnits.StrictThreeFaces

@[expose] public section

/-! # The functors of internal globular cells and their corepresentability -/
namespace WeakUnits.Geometry.Unital
open CategoryTheory Limits Categories Opposite
open Theta Theta.Site StrictTower Sites.CollapseQuotient
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ}

namespace Disks
open StrictTower.Globes
variable {k : ℕ}

def sections (n k : ℕ) : StrictCat n ⥤ Type where
  obj X := (cells n k).obj X.val
  map f := TypeCat.ofHom ((cells n k).map f)
  map_id X := by ext a; exact (cells n k).ident a
  map_comp f g := by ext a; exact (cells n k).comp f g a

def disk (n k : ℕ) : StrictCat n := ⟨globe n k⟩

def evaluated (A : StrictCat n) : (disk n k ⟶ A) ≃ (sections n k).obj A where
  toFun := (globular n k).read
  invFun := (globular n k).name
  left_inv := (globular n k).name_read
  right_inv := (globular n k).read_name

def corepresents (n k : ℕ) : coyoneda.obj (op (disk n k)) ≅ sections n k :=
  NatIso.ofComponents (fun A => (evaluated A).toIso)
    fun g => by ext f; exact (globular n k).post f g

def bound (n k : ℕ) (b : Bool) : sections n (k+1) ⟶ sections n k where
  app X := TypeCat.ofHom (StrictTower.Globes.side n k b X.val)
  naturality _ _ f := by ext s; exact side_map n k b f s

def inclusion (n k : ℕ) (b : Bool) : disk n k ⟶ disk n (k+1) :=
  (description n).on (StrictTower.Globes.face n k b)

theorem boundary (n k : ℕ) (b : Bool) :
    coyoneda.map (inclusion n k b).op ≫ (corepresents n k).hom =
      (corepresents n (k+1)).hom ≫ bound n k b := by
  ext A f
  exact side_read n k b f

theorem free (A : StrictCat n) (s : (sections n k).obj A) :
    ∃! f : disk n k ⟶ A, (sections n k).map f (generator n k) = s := free_globe s

end Disks
end
end WeakUnits.Geometry.Unital
