module
public import WeakUnits.IntrinsicNames

@[expose] public section

/-! # Functorial disjoint union of event sets in both lower dimensions -/
namespace WeakUnits.Rewriting
open Marked Cube

variable {P : Rules} {Z : Three P} {I J K L : Type} {a b : Cell3 Z} {d : Axis}
    {p : Script Z I} {q : Script Z J} {r : Script Z K} {s : Script Z L}

theorem Axis.repaint_packed (d : Axis) (x y : Cell P) (p : Script Z I) (q : Script Z J)
    (f : I → K) (g : J → L) :
    repaint (Sum.map f g) (d.packed y x p q) = d.packed y x (repaint f p) (repaint g q) := by
  simp [packed,repaint,Slot.named,Function.comp_def,Prod.map]

theorem Marked.Realizes.repaint {f : I → K} (h : Realizes p a) (k : Realizes r a)
    (m : Identifies p r f) : Realizes (repaint f p) a := by
  refine ⟨k.enum.transfer (Reach.symm m).perm,?_⟩
  rw [plain_repaint]
  exact h.rep

theorem Marked.Identifies.product {f : I → K} {g : J → L} (h : Realizes p a) (k : Realizes q b)
    (h' : Realizes r a) (k' : Realizes s b) (e : d.Fits a.src b.src)
    (m : Identifies p r f) (n : Identifies q s g) :
    Identifies (d.packed b.src a.dst p q) (d.packed b.src a.dst r s) (Sum.map f g) := by
  rw [Identifies,Axis.repaint_packed]
  exact e.packed (h.repaint h' m).runs (k.repaint k' n).runs m n

theorem Axis.order_product [DecidableEq I] [DecidableEq J]
    (e : d.Fits a.src b.src) (h : Realizes p a) (k : Realizes q b) :
    Realizes (d.packed b.src a.dst p q) (d.lower a b) ∧
      before (d.packed b.src a.dst p q) = sumOrder (before p) (before q) :=
  ⟨h.product k e,product_order e h.runs k.runs h.enum k.enum⟩

theorem Axis.discrete_product (e : d.Fits a.src b.src) :
    (d.lower a b).Discrete ↔ a.Discrete ∧ b.Discrete := by
  obtain ⟨_,p,h⟩ := exists_script a
  obtain ⟨_,q,k⟩ := exists_script b
  obtain ⟨m,r⟩ := order_product e h k
  rw [m.discrete_iff,r,h.discrete_iff,k.discrete_iff]
  constructor
  · intro f
    exact ⟨fun i j => f (.inl i) (.inl j),fun i j => f (.inr i) (.inr j)⟩
  rintro ⟨f,g⟩ (i|i) (j|j)
  · exact f i j
  · exact id
  · exact id
  · exact g i j

theorem Cell3.discrete_id (Z : Three P) (x : Cell P) : (Cell3.id (Z := Z) x).Discrete := by
  apply (discrete_iff (Path3.id x)).mpr
  intro i
  exact Fin.elim0 i

theorem Cell3.discrete_single (a : Action Z) : (Cell3.single a).Discrete := by
  apply (discrete_iff (Path3.single a)).mpr
  intro i j
  have e : i = j := Subsingleton.elim (α := Fin 1) i j
  rw [e]; exact (strict_order _).1 _

end WeakUnits.Rewriting
