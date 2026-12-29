module
public import WeakUnits.VerticalSaturation
public import WeakUnits.RelativeFibreTest

@[expose] public section

/-! # Equivalence onto the union of represented components is a fibrewise property -/
namespace WeakUnits.Pasting
noncomputable section
namespace ComponentsOf
variable {A B S : Simp} {n : Nat} {p : Map A S} {q : Map B S} {f : Map A B} {r : Map B A}
open Arc (Rel Joins fibre)

open Degeneracy (inject)

variable (a : f.thenMap q = p) (b : r.thenMap p = q) (d : f.thenMap r = identity A)
  (k : KanFibration q)

def projection (f : Map A B) (q : Map B S) := f.saturation.incl.thenMap q

def identify_fibre (a : f.thenMap q = p) (b : r.thenMap p = q)
    (d : f.thenMap r = identity A) (k : KanFibration q) (s : S.obj 0) :
    SimpIso (fibre (projection f q) s).toSimp (overFibre a s).saturation.toSimp where
  to :=
    { app := fun t => ⟨⟨t.val.val,t.property⟩,
        (fibre_image a b d k ⟨t.val.val,t.property⟩).mp t.val.property⟩
      natural := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  inv :=
    { app := fun t => ⟨⟨t.val.val,(fibre_image a b d k t.val).mpr t.property⟩,t.val.property⟩
      natural := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  left _ := Subtype.ext (Subtype.ext rfl)
  right _ := Subtype.ext (Subtype.ext rfl)

include b d k in
theorem inject_fibres (j : KanFibration p) (h : KanObject S) :
    HEquiv (inject f) ↔ ∀ s, HEquiv (inject (overFibre a s)) := by
  have l : KanFibration (projection f q) := fibration (saturated f) k
  have v : (inject f).thenMap (projection f q) = p := a
  constructor
  · intro w s
    exact (Over.equiv p (projection f q) (f := inject f) (g := identity S)
      (fun t => congrArg (fun g => Map.app g t) v) (x := s) rfl j l h h w
        ⟨identity _,.refl _,.refl _⟩).comp (HEquiv.of_iso (identify_fibre a b d k s))
  intro w
  apply MappingPath.by_fibres (f := inject f) (g := identity S) p (projection f q)
    (fun t => congrArg (fun g => Map.app g t) v) j l h h ⟨identity _,.refl _,.refl _⟩
  intro s
  apply HEquiv.cancel_right (HEquiv.of_iso (identify_fibre a b d k s))
  exact w s

end ComponentsOf
end
end WeakUnits.Pasting
