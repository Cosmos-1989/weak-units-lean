module
public import WeakUnits.PortGraph

@[expose] public section

/-! # Changes of wire colour across an ordered boundary -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ports
open Wiring.Address
variable {G : U.Ends → Type} {l r m s n : Forest} {i j k : Nat}
    {α β γ : Name} {x y z : Tile G} {u v w : Tile (Tagged G)} {D : Widths U}
    {χ : Name → Prop}

def atWire (l : Forest) (i : Nat) : Name := l[i]?.getD []

theorem inside (q : i < l.length) : atWire l i ∈ l := by
  unfold atWire
  rw [List.getElem?_eq_getElem q]
  exact List.getElem_mem q

theorem left (q : i < l.length) : atWire (l ++ r) i = atWire l i := by
  unfold atWire
  rw [List.getElem?_append_left q]

theorem right (q : l.length ≤ i) : atWire (l ++ r) i = atWire r (i - l.length) := by
  unfold atWire
  rw [List.getElem?_append_right q]

theorem tail (q : 0 < r.length) :
    atWire (l ++ r) ((l ++ r).length - 1) = atWire r (r.length - 1) := by
  rw [List.length_append,right (by omega),show l.length + r.length - 1 - l.length = r.length - 1 by omega]

def Break (χ : Name → Prop) (l : Forest) (k : Nat) :=
  0 < k ∧ k < l.length ∧ χ (atWire l (k-1)) ≠ χ (atWire l k)

theorem Break.leftward (h : Break χ (l ++ r) k) (e : k < l.length) : Break χ l k := by
  have b := h.2.2
  rw [left (by omega : k - 1 < l.length),left e] at b
  exact ⟨h.1,e,b⟩

theorem Break.rightward (h : Break χ (l ++ r) k) (e : l.length < k) :
    Break χ r (k - l.length) := by
  obtain ⟨_,v,b⟩ := h
  rw [List.length_append] at v
  rw [right (by omega : l.length ≤ k-1),right (Nat.le_of_lt e),
    show k-1-l.length = k-l.length-1 by omega] at b
  exact ⟨by omega,by omega,b⟩

theorem Break.append (h : Break χ l k) (r : Forest) : Break χ (l ++ r) k := by
  obtain ⟨a,v,b⟩ := h
  refine ⟨a,by rw [List.length_append]; omega,?_⟩
  rw [left (by omega : k-1 < l.length),left v]
  exact b

theorem Break.prepend (h : Break χ r k) (l : Forest) : Break χ (l ++ r) (l.length+k) := by
  obtain ⟨a,v,b⟩ := h
  refine ⟨by omega,by rw [List.length_append]; omega,?_⟩
  rw [right (by omega : l.length ≤ l.length+k-1),right (Nat.le_add_right _ _),
    show l.length+k-1-l.length = k-1 by omega,Nat.add_sub_cancel_left]
  exact b

theorem boundary (a : 0 < l.length) (b : 0 < r.length) :
    Break χ (l ++ r) l.length ↔ χ (atWire l (l.length-1)) ≠ χ (atWire r 0) := by
  unfold Break
  rw [left (by omega : l.length-1 < l.length),right (Nat.le_refl _),Nat.sub_self,List.length_append]
  exact ⟨fun p => p.2.2,fun p => ⟨a,by omega,p⟩⟩

theorem no_change (h : ∀ k, ¬ Break χ l k) (a : α ∈ l) : χ (atWire l 0) = χ α := by
  obtain ⟨i,v⟩ := List.mem_iff_getElem?.mp a
  have p : i < l.length := (List.getElem?_eq_some_iff.mp v).choose
  have k : atWire l i = α := by unfold atWire; rw [v]; rfl
  rw [← k]
  clear k v
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (ih (Nat.lt_of_succ_lt p)).trans (Classical.byContradiction fun g =>
      h _ ⟨Nat.zero_lt_succ _,p,g⟩)

end Ports

end
end WeakUnits.Cells.Plane
