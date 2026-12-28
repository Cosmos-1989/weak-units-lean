module
public import Geometry.SelectedComponents

@[expose] public section

/-! # Equivalence spaces in the localization and their action by relative functors -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]

open Select (Test)
open SSet (π₀)
variable (x y : C.Obj)

abbrev arrows := MG.maps (identities C) x y

def isoTest : Test (arrows (C := C) x y) where
  holds z := IsIso (quasiHom (C := C) x y (π₀.mk z))
  invariant h :=
    iff_of_eq (congrArg (fun p => IsIso (quasiHom (C := C) x y p))
      (congrArg (Large.componentEquiv _) h))

def equivalences : (HomSpace (C := C) x y).Subcomplex :=
  Selected.sub (isoTest (C := C) x y)

abbrev EquivSpace := (equivalences (C := C) x y : SSet)

theorem equivalents_full :
    equivalences (C := C) x y =
      Joyal.full (X := HomSpace (C := C) x y)
        (fun z => IsIso (quasiHom (C := C) x y (π₀.mk z))) :=
  Selected.full (isoTest (C := C) x y)

theorem equivalents_kan : SSet.KanComplex (EquivSpace (C := C) x y) :=
  Selected.kan (isoTest (C := C) x y) (MG.maps_kan (identities C) x y)

theorem mem_equivalences_iff (z : (HomSpace (C := C) x y) _⦋0⦌) :
    z ∈ (equivalences (C := C) x y).obj (op ⦋0⦌) ↔
      IsIso (quasiHom (C := C) x y (π₀.mk z)) :=
  Select.vertex (isoTest (C := C) x y) z

variable {D : Relative.{1,0}} [(weak D).IsMultiplicative]
    (F : RelFun C D) (d : Ordinary.Equivalence F.induced)

include d in
theorem reflects_equivalences :
    equivalences (C := C) x y =
      (equivalences (C := D) (F.obj x) (F.obj y)).preimage (onHom F x y) :=
  Selected.preimage (isoTest (C := C) x y) (isoTest (C := D) _ _)
    (MG.action F (identities C) (identities D) x y) (fun z => iso_detected F d x y (π₀.mk z))

theorem preserves_iso (z : π₀ (HomSpace (C := C) x y))
    (h : IsIso (quasiHom (C := C) x y z)) :
    IsIso (quasiHom (C := D) (F.obj x) (F.obj y) (SSet.mapπ₀ (onHom F x y) z)) := by
  apply (isIso_comp_left_iff (eqToHom (quasiImage_map F x)) _).mp
  rw [← map_quasiHom]
  infer_instance

def onEquiv : EquivSpace (C := C) x y ⟶ EquivSpace (C := D) (F.obj x) (F.obj y) :=
  Large.induced (cut (MG.action F (identities C) (identities D) x y)
    (U := Select.part (isoTest (C := C) x y))
    (V := Select.part (isoTest (C := D) (F.obj x) (F.obj y))) (by
      intro p k z h
      let f := MG.action F (identities C) (identities D) x y
      apply (Select.contains (isoTest (C := D) (F.obj x) (F.obj y)) 0 (f.app z)).mpr
      unfold Tamsamani.atVertex
      erw [← f.nat () (Tamsamani.Delta.point 0) z]
      exact preserves_iso x y F (π₀.mk (Tamsamani.atVertex (arrows (C := C) x y) 0 z)) h))

theorem onEquiv_commutes :
    onEquiv x y F ≫ (equivalences (C := D) (F.obj x) (F.obj y)).ι =
      (equivalences (C := C) x y).ι ≫ onHom F x y := rfl

include d in
theorem pullback_equivalences :
    IsPullback (equivalences (C := C) x y).ι (onEquiv x y F) (onHom F x y)
      (equivalences (C := D) (F.obj x) (F.obj y)).ι :=
  Selected.isPullback (isoTest (C := C) x y) (isoTest (C := D) _ _)
    (MG.action F (identities C) (identities D) x y) (fun z => iso_detected F d x y (π₀.mk z))

include d in
theorem detects_equivalences (g : MG.Equivalence F) :
    SegalFibre.Detected (onEquiv x y F) :=
  Selected.detected (isoTest (C := C) x y) (isoTest (C := D) _ _)
    (MG.action F (identities C) (identities D) x y) (fun z => iso_detected F d x y (π₀.mk z))
    (MG.mapping_equivalence (identities C) (identities D) g x y)

end
end WeakUnits.Geometry.Localization
