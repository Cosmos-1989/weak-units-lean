module
public import Geometry.OccurrenceExtensions

@[expose] public section

/-! # The equivalence between linear extensions and sequential histories -/

namespace WeakUnits.Geometry.Occurrence
open Words Cutting
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a b c : C}

abbrev Histories (M : Model G C) (a : C) := {l : List G // M.presents a l}

theorem read_from (p : Schedule K a) : ∃ l, (K.D a).run p.val l :=
  (K.D a).schedule p.property.1 p.property.2

def readings (K : Book M) (a : C) : Schedule K a ≃ Histories M a where
  toFun p := ⟨(read_from p).choose,(K.D a).valid.mpr ⟨_,(read_from p).choose_spec⟩⟩
  invFun h := ⟨((K.D a).valid.mp h.property).choose,
    (K.D a).orders ((K.D a).valid.mp h.property).choose_spec⟩
  left_inv p := by
    apply Subtype.ext
    exact (K.D a).named
      ((K.D a).valid.mp (show M.presents a (read_from p).choose from
        (K.D a).valid.mpr ⟨_,(read_from p).choose_spec⟩)).choose_spec
      (read_from p).choose_spec
  right_inv h := by
    apply Subtype.ext
    exact (K.D a).actual
      (read_from (K:=K) (a:=a) ⟨((K.D a).valid.mp h.property).choose,
        (K.D a).orders ((K.D a).valid.mp h.property).choose_spec⟩).choose_spec
      ((K.D a).valid.mp h.property).choose_spec

def histories (K : Book M) (a : C) : Extension K a ≃ Histories M a :=
  (schedules K a).trans (readings K a)

theorem histories_iff (p : Extension K a) (l : Histories M a) :
    histories K a p = l ↔ (K.D a).run (word p.val) l.val := by
  have t : (K.D a).run (word p.val) (histories K a p).val :=
    (read_from (schedules K a p)).choose_spec
  exact ⟨fun h => h ▸ t,fun g => Subtype.ext ((K.D a).actual t g)⟩

open Rewriting
variable {P : Rules} {Z : Three P} {D : Computad Z} {x y : D.graph.Obj}

def based (p : D.Top x y) :
    Extension (spaceBook Z) p.val ≃ {l : Steps3 Z // Computad.Reading p l} :=
  (histories (spaceBook Z) p.val).trans
    (Equiv.subtypeEquivRight fun l => (Computad.reading_iff p l).symm)

def planar (p : D.Two x y) :
    Extension (planeBook P) p.val ≃ {l : List (Step P) // p.val.Presents l} :=
  histories (planeBook P) p.val

end
end WeakUnits.Geometry.Occurrence
