module
public import Geometry.ProperFaceColimits

@[expose] public section

/-! # The actual Yoneda diagrams and the induced map from the ambient core to the proper part -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Support Theta.Support.Boundary
namespace ProperFaces
variable {C : Theta.Cat} {S : Support C} {z : C.Obj}

def whole (S : Support C) (z : C.Obj) :
    representables S z ≅ pieces (allFaces S z) :=
  NatIso.ofComponents (fun p => NatIso.ofComponents
    (fun x => (show (x.unop ⟶ (source S z).obj p) ≃
        {_a : x.unop ⟶ (source S z).obj p // True} from
      ⟨fun a => ⟨a,trivial⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩).toIso)
      (fun _ => rfl)) (fun _ => rfl)

def union (S : Support C) (z : C.Obj) : Cocone (representables S z) :=
  (Cocone.precompose (whole S z).hom).obj (assembled (allFaces S z))

def proper_colimit (S : Support C) (z : C.Obj) : IsColimit (union S z) :=
  (IsColimit.precomposeHomEquiv (whole S z) _).symm (colimiting _)

theorem leg (p : Index S z) :
    (union S z).ι.app p ≫ (J S z).ι =
      CategoryTheory.yoneda.map
        (show (source S z).obj p ⟶ shape (C := C) z from p.val.inc) := rfl

variable (ng : ¬ S.globe z)

def coreArrows : cores ng ⟶ representables S z where
  app p := (Sc S p.val.src).ι
  naturality _ _ _ := rfl

def inclusion : (Sc S z).toFunctor ⟶ (J S z).toFunctor :=
  Subfunctor.homOfLe (show Sc S z ≤ J S z from fun _ {_} h => S.core_below ng _ h)

theorem induced :
    (core_colimit ng).desc ((Cocone.precompose (coreArrows ng)).obj (union S z)) =
      inclusion ng := by
  symm
  refine (core_colimit ng).uniq
    ((Cocone.precompose (coreArrows ng)).obj (union S z)) (inclusion ng) ?_
  intro p
  rfl

theorem triangle : inclusion ng ≫ (J S z).ι = (Sc S z).ι := rfl

end ProperFaces
end
end WeakUnits.Geometry.Sites
