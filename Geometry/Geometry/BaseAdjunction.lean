module
public import Geometry.BaseCategories
public import Mathlib.CategoryTheory.Adjunction.Basic

@[expose] public section

/-! # Collapsing top strings is right adjoint to inclusion of the base category -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open Theta Site Collapse Dimension
namespace Labelled
variable {N M : SetPre (theta n)} {r : N.obj (topGlobe n).obj}
    {s : M.obj (topGlobe n).obj}

open ObjectProperty (homMk)
variable {B : Thin} (h : Fibre.Rigid N r)
  (U : Cutting.BaseSection (Fibre.all N r) B (Fibre.IsBase (N := N) (r := r)))

def index : IsoCat (Bases N r) (Obj B) :=
  (baseIso h).trans (iso U.identify)

def flattenObj (x : Labelled N r) : Bases N r :=
  ⟨⟨U.lift.app (U.project.app x.data)⟩,U.lands _⟩

def flatten : Labelled N r ⥤ Bases N r where
  obj := flattenObj U
  map f := homMk ((recover h).map (homOfLE (U.lift.mono (U.project.mono
    ⟨f.val,f.property⟩))))
  map_id _ := ObjectProperty.hom_ext _ (unique h _ _)
  map_comp _ _ := ObjectProperty.hom_ext _ (unique h _ _)

theorem projection :
    flatten h U ⋙ (index h U).functor = read N r ⋙ functor U.project :=
  functor_ext fun _ => U.retract _

theorem retract : forgetBase N r ⋙ flatten h U = 𝟭 (Bases N r) := by
  apply (index h U).comp_functor_injective
  exact functor_ext fun _ => U.retract _

def refineBase (x : Labelled N r) : (forgetBase N r).obj ((flatten h U).obj x) ⟶ x :=
  (recover h).map (homOfLE (U.counit x.data))

def adjunction : forgetBase N r ⊣ flatten h U where
  unit := eqToHom (retract h U).symm
  counit := { app := refineBase h U
              naturality := fun _ _ _ => unique h _ _ }
  left_triangle_components _ := unique h _ _
  right_triangle_components _ := ObjectProperty.hom_ext _ (unique h _ _)

end Labelled

end
end WeakUnits.Geometry.Subdivision
