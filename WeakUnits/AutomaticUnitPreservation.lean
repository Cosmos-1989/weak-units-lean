module
public import WeakUnits.UnitsOnEndomorphisms

@[expose] public section

/-! # A strict Dwyer–Kan equivalence automatically preserves every weak unit -/
namespace WeakUnits.Cells.Native.Tower.Strict
open Theta Theta.Site Theta.Positive
open Tensor
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Tower w S n} {Y : Tower w T n}
    (r : X.Recursive) (s : Y.Recursive) {p : Strict f X Y}

include r s

/-- No markedness assumption is made on the strict map. -/
theorem marked_of_dk (v : p.DK) : p.Marked := by
  induction p with
  | last _ => exact fun _ i => Fin.elim0 i
  | @step B C d n S T f h A A' U V F q ih =>
    have e := ih r.tail s.tail v.2
    apply (marked_cells r s _).mpr
    have k := (criterion r.tail s.tail e).mpr v.2
    exact ⟨Coherent.preserves_from_ends e r s (fun _ x => k (bd x x)),
      (marked_cells r.tail s.tail _).mp e⟩

theorem dk_iff_realized :
    p.DK ↔ ∃ e : p.Marked, ∀ a, Realization.Pointwise (e.action a) :=
  ⟨fun t => ⟨marked_of_dk r s t,(criterion r s _).mpr t⟩,
    fun ⟨e,v⟩ => (criterion r s e).mp v⟩

theorem cells_iff_realized :
    p.cellDK ↔ ∃ e : p.Marked, ∀ a, Realization.Pointwise (e.action a) :=
  (dk_cells s _).symm.trans (dk_iff_realized r s)

theorem functorial_of_dk (v : p.DK) : Tensor.Preserves p :=
  (Tensor.morphism ((functorial_iff _).mpr r) ((functorial_iff _).mpr s) _).mpr
    (marked_of_dk r s v)

end
end WeakUnits.Cells.Native.Tower.Strict
