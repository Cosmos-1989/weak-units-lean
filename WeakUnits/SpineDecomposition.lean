module
public import WeakUnits.VertexFibration
public import WeakUnits.RowFamilies
public import WeakUnits.TamsamaniSegal

@[expose] public section

/-! # Every nonconstant simplex of the horizontal spine uses one unique edge -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace FixedSpine
open CSS (row rowMap spine)
open Rows (act)
variable {X Y : Space.{1} 1} {T : Space.{1} 0} {a : Tuple X m} {d : Delta n m}

def Short (d : Delta n m) := ∀ i j, (d.app i).val ≤ (d.app j).val + 1

theorem Short.pre (s : Short d) (b : Delta k n) : Short (b.comp d) :=
  fun i j => s (b.app i) (b.app j)

theorem position (i : Fin m) (j : Fin 2) :
    ((spineEdge i).app j).val = i.val + j.val := by
  simp only [spineEdge, Delta.edge]
  split <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

theorem short_edge (i : Fin m) : Short (spineEdge i) := by
  intro j k
  rw [position,position]
  omega

theorem factor (h : Short d) (u : ¬ Const d) :
    ∃ (i : Fin m) (t : Delta n 1), t.comp (spineEdge i) = d := by
  obtain ⟨j,e⟩ := not_forall.mp u
  have lo (k) := d.mono 0 k (Fin.zero_le k)
  have hi (k) := h k 0
  let i : Fin m := ⟨(d.app 0).val, by have := lo j; omega⟩
  let t : Delta n 1 := {
    app k := ⟨(d.app k).val - (d.app 0).val,by have := hi k; omega⟩
    mono k l r := Nat.sub_le_sub_right (d.mono k l r) _ }
  refine ⟨i,t,Delta.ext ?_⟩
  intro k
  apply Fin.ext
  change ((spineEdge i).app (t.app k)).val = _
  rw [position]
  exact Nat.add_sub_of_le (lo k)

theorem unique_edge {i j : Fin m} {t b : Delta n 1} (u : ¬ Const d)
    (f : t.comp (spineEdge i) = d) (g : b.comp (spineEdge j) = d) :
    i = j ∧ t = b := by
  have left (k) : i.val + (t.app k).val = (d.app k).val := by
    rw [← position,← f]; rfl
  have right (k) : j.val + (b.app k).val = (d.app k).val := by
    rw [← position,← g]; rfl
  obtain ⟨l,e⟩ := not_forall.mp u
  have ij : i = j := by
    have := left 0
    have := right 0
    have := left l
    have := right l
    omega
  subst j
  exact ⟨rfl,Delta.ext fun k => Fin.ext (Nat.add_left_cancel ((left k).trans (right k).symm))⟩

theorem edge_const {i : Fin m} {t : Delta n 1}
    (h : Const (t.comp (spineEdge i))) : Const t := by
  intro k
  have e := congrArg Fin.val (h k)
  simp only [Delta.comp,position] at e
  exact Fin.ext (Nat.add_left_cancel e)

end FixedSpine
end
end WeakUnits.Rezk.Kan.MG
