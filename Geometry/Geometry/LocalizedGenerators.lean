module
public import Geometry.WordComponents
public import WeakUnits.LocalizedPoints

@[expose] public section

/-! # Original arrows in the component presentation of the localization -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]

def originalVertex {x y : C.Obj} (f : C.Hom x y) : (HomSpace (C := C) x y) _⦋0⦌ :=
  (MG.localizedPoints (identities C) x y).app (p := ()) (k := 0) f

theorem original_generator {x y : C.Obj} (f : C.Hom x y) :
    quasiHom (C := C) x y (SSet.π₀.mk (originalVertex (C := C) f)) =
      (intoHo C).map (X := ⟨x⟩) (Y := ⟨y⟩) f := by
  apply congrArg SSet.HomotopyCategory.homMk
  apply SSet.Edge.ext
  let z := (CategoryTheory.nerve.edgeMk (C := Base C) (x := ⟨x⟩) (y := ⟨y⟩) f).edge
  exact congrArg ((MG.localize (identities C)).app (p := MG.edge) (k := 0))
    (MG.recover (A := C) (string z))

theorem original_component {x y : C.Obj} (f : C.Hom x y) :
    SSet.π₀.mk (originalVertex (C := C) f) = wordComponents (C := C) x y (C.embed.map f) := by
  apply (quasiHom (C := C) x y).injective
  exact (original_generator (C := C) f).trans (components_arrow (C := C) x y (C.embed.map f)).symm

end
end WeakUnits.Geometry.Localization
