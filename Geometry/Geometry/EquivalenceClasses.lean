module
public import Geometry.SelectedClasses
public import Geometry.EquivalenceSubcomplex

@[expose] public section

/-! # Components of the equivalence space are isomorphisms of localized objects -/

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

open SSet (mapπ₀)

def asArrow (p : π₀ (EquivSpace (C := C) x y)) :
    quasiImage (C := C) x ⟶ quasiImage (C := C) y :=
  quasiHom (C := C) x y (mapπ₀ (equivalences (C := C) x y).ι p)

theorem isIso_asArrow (p : π₀ (EquivSpace (C := C) x y)) :
    IsIso (asArrow (C := C) x y p) := by
  obtain ⟨z,rfl⟩ := π₀.mk_surjective p
  exact (mem_equivalences_iff (C := C) x y z.val).mp z.property

theorem has_class (p : π₀ (HomSpace (C := C) x y)) :
    p ∈ Set.range (mapπ₀ (equivalences (C := C) x y).ι) ↔
      IsIso (quasiHom (C := C) x y p) := by
  obtain ⟨z,rfl⟩ := π₀.mk_surjective p
  exact Selected.image (isoTest (C := C) x y) z

def asIsomorphism (p : π₀ (EquivSpace (C := C) x y)) :
    quasiImage (C := C) x ≅ quasiImage (C := C) y :=
  @asIso _ _ _ _ _ (isIso_asArrow (C := C) x y p)

theorem classes_bijective : Function.Bijective (asIsomorphism (C := C) x y) := by
  constructor
  · intro p q e
    apply Selected.injective (isoTest (C := C) x y)
    apply (quasiHom (C := C) x y).injective
    exact congrArg Iso.hom e
  intro i
  obtain ⟨p,e⟩ := (quasiHom (C := C) x y).surjective i.hom
  have w : IsIso (quasiHom (C := C) x y p) := by rw [e]; infer_instance
  obtain ⟨q,rfl⟩ := (has_class (C := C) x y p).mpr w
  exact ⟨q,Iso.ext e⟩

def isoClasses : π₀ (EquivSpace (C := C) x y) ≃
    (quasiImage (C := C) x ≅ quasiImage (C := C) y) :=
  Equiv.ofBijective _ (classes_bijective (C := C) x y)

end
end WeakUnits.Geometry.Localization
