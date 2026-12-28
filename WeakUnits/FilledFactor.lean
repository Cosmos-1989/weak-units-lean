module
public import WeakUnits.ProductProjections
public import WeakUnits.StrictProductProperty
public import WeakUnits.CoverCancellation

@[expose] public section

/-! # Products with a filled tower in the category of unit-preserving maps -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n : Nat}
    {S : Signature B d} {T : Signature C d} {R : Signature D d}

variable {E : Type} {K : Signature E d} {l : FaceMap K R} {f : FaceMap R S} {g : FaceMap R T}
    {X : Tower 4 K n} {U : Tower 4 S n} {V : Tower 4 T n}

open J (Filled)
variable {s : Strict (l.seq f) X U} {t : Strict (l.seq g) X V}

theorem snd_factor (r : Filled U) :
    ((zip (l := l) (f := f) (g := g) s t).preservesCells ↔ t.preservesCells) ∧
    ((zip (l := l) (f := f) (g := g) s t).cellDK ↔ t.cellDK) := by
  let u := zip (l := l) (f := f) (g := g) s t
  have v := snd_cover V r g f
  have e := (zip_proj (l := l) (f := f) (g := g) s t).2
  have a := v.cancel_units (p := u)
  have b := v.cancel_dk (p := u)
  change u.seq (product f g U V).snd = _ at e
  rw [e] at a b
  exact ⟨a.symm,b.symm⟩

theorem fst_factor (r : Filled V) :
    ((zip (l := l) (f := f) (g := g) s t).preservesCells ↔ s.preservesCells) ∧
    ((zip (l := l) (f := f) (g := g) s t).cellDK ↔ s.cellDK) := by
  let u := zip (l := l) (f := f) (g := g) s t
  have v := fst_cover U r f g
  have e := (zip_proj (l := l) (f := f) (g := g) s t).1
  have a := v.cancel_units (p := u)
  have b := v.cancel_dk (p := u)
  change u.seq (product f g U V).fst = _ at e
  rw [e] at a b
  exact ⟨a.symm,b.symm⟩

/-- The cone is universal also with unit-preserving arrows.
It suffices that one factor has inhabited lower fibres and singleton top fibres. -/
theorem universal (r : Filled U ∨ Filled V) (a : s.preservesCells) (b : t.preservesCells) :
    ∃ u : Strict l X (product f g U V).obj, u.preservesCells ∧
      u.seq (product f g U V).fst = s ∧ u.seq (product f g U V).snd = t ∧
      ∀ v : Strict l X (product f g U V).obj, v.seq (product f g U V).fst = s →
        v.seq (product f g U V).snd = t → v = u := by
  have p := zip_proj (l := l) (f := f) (g := g) s t
  refine ⟨zip (l := l) (f := f) (g := g) s t,?_,p.1,p.2,fun v => unique s t v⟩
  exact r.elim (fun h => (snd_factor h).1.mpr b) (fun h => (fst_factor h).1.mpr a)

end
end WeakUnits.Cells.Native.Tower.Tensor
