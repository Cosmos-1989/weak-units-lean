module
public import Geometry.InternalAttachmentCriterion
public import WeakUnits.StrictTripleAction

@[expose] public section

/-! # The three-column tester represents internal horizontal triples -/
namespace WeakUnits.Geometry.Unital
open CategoryTheory Limits Categories Opposite
open Theta Theta.Site StrictTower Sites.CollapseQuotient
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ}

namespace Disks
open StrictTower.Globes
variable {k : ℕ}

open StrictTower.Computad Rewriting.Computad.HorizontalScreen
variable {A B : StrictCat 3}

def board : StrictCat 3 := ⟨StrictTower.Computad.test.shape tripleShape⟩

def coordinates (A : StrictCat 3) : (board ⟶ A) ≃ Row A.val where
  toFun := factors
  invFun := composeName
  left_inv := name_factors
  right_inv := factors_name

theorem action (u : board ⟶ A) (f : A ⟶ B) :
    coordinates B (u ≫ f) = (coordinates A u).map f :=
  factors_map f (globular 2 1) u

def triples : StrictCat 3 ⥤ Type where
  obj A := Row A.val
  map f := TypeCat.ofHom (Triple.map f)
  map_id A := by
    ext s
    obtain ⟨u,rfl⟩ := (coordinates A).surjective s
    exact (action u (𝟙 A)).symm.trans (congrArg (coordinates A) (Category.comp_id _))
  map_comp f g := by
    ext s
    obtain ⟨u,rfl⟩ := (coordinates _).surjective s
    exact (action u (f ≫ g)).symm.trans ((congrArg (coordinates _) (Category.assoc u f g).symm).trans
      ((action (u ≫ f) g).trans (congrArg (Triple.map g) (action u f))))

def rowIso : coyoneda.obj (op board) ≅ triples :=
  NatIso.ofComponents (fun A => (coordinates A).toIso) fun f => by ext u; exact action u f

def outer : disk 3 2 ⟶ board := StrictTower.Computad.test.on row.total
def inner : disk 3 2 ⟶ board := StrictTower.Computad.test.on row.middle

theorem composite (u : board ⟶ A) :
    evaluated (k := 2) A (outer ≫ u) = (coordinates A u).total (pairs 2 1) :=
  total_product u

theorem middle (u : board ⟶ A) :
    evaluated (k := 2) A (inner ≫ u) = (coordinates A u).middle :=
  middle_factor u

end Disks
end
end WeakUnits.Geometry.Unital
