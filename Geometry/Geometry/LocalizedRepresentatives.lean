module
public import Geometry.ComponentsDetectIsomorphisms

@[expose] public section

/-! # Actual presheaf representatives for vertices of the source mapping spaces -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]

open scoped WeakUnits.Geometry.Sites
open SSet (π₀ mapπ₀)
open Theta Theta.Site
open Large (raiseComponents)
namespace Representative
variable {I : Theta.Cat} (P : Sites.Presented I)
    (F : RelFun C (Sites.models P.models)) {x y : C.Obj}
    (z : (HomSpace (C := C) x y) _⦋0⦌)

def simplex : (Sites.Mapping (F.obj x).obj (F.obj y).obj) _⦋0⦌ :=
  (P.pullToModels F x y).app (p := ()) (k := 0) z

def chosen : (F.obj x).obj ⟶ (F.obj y).obj :=
  (Sites.vertices _ _).symm (simplex P F z)

theorem vertex : (Sites.readMap (chosen P F z)).plain = simplex P F z :=
  (Sites.vertices _ _).apply_symm_apply _

theorem represents (d : Ordinary.FullyFaithful F.induced) :
    P.sourceComponents (F := F) d x y (π₀.mk z) = Sites.component (chosen P F z) := by
  apply (raiseComponents _).injective
  rw [← P.toMapping_components d x y, Sites.component,Large.raise_mk]
  exact congrArg (fun a => π₀.mk (X := Large.upSet _) (ULift.up a)) (vertex P F z).symm

theorem iso (d : Ordinary.Equivalence F.induced) :
    IsIso (quasiHom (C := C) x y (π₀.mk z)) ↔
      (Sites.models P.models).weak
        (ObjectProperty.homMk (X := F.obj x) (Y := F.obj y) (chosen P F z)) :=
  iso_representative P F d _ (represents P F z d.1)

end Representative
end
end WeakUnits.Geometry.Localization
