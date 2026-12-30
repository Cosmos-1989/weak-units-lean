module
public import WeakUnits.StrictCellDetection

@[expose] public section

/-! # The recursive test is equivalent to bijections on all parallel classes -/
namespace WeakUnits.Cells.Native.Tower.Strict
open Theta Theta.Site Theta.Positive
open Tensor Coord
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Tower w S n} {Y : Tower w T n}
    (r : X.Recursive) (s : Y.Recursive) {p : Strict f X Y}

/-- Test both directions on the classes at every actual boundary.
The relation in the last layer is equality. -/
def exactFibre {B C : Type} {d n : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Tower w S n} {Y : Tower w T n} (p : Strict f X Y) : Prop :=
  ∀ a, (∀ x y, equivalent X a x y ↔
    equivalent Y (f.map a) ((head p).val a x) ((head p).val a y)) ∧
    ∀ v, ∃ u, equivalent Y (f.map a) ((head p).val a u) v

def exactCells : {B C : Type} → {d n : Nat} → {S : Signature B d w} → {T : Signature C d w} →
    {f : FaceMap S T} → {X : Tower w S n} → {Y : Tower w T n} → Strict f X Y → Prop
  | _,_,_,_,_,_,_,_,_,.last b => exactFibre (.last b)
  | _,_,_,_,_,_,_,_,_,@Strict.step _ _ _ _ _ _ _ _ h _ _ _ _ b q =>
    exactFibre (.step (h := h) b q) ∧ exactCells q

include r s in
theorem exact_of_dk (h : p.cellDK) : exactCells p := by
  have t : exactFibre p := fun a => ⟨detects_pair r s h a,covers_classes h a⟩
  induction p with
  | last b => exact t
  | step b p ih =>
    exact ⟨t,ih r.tail s.tail h.2 (fun a => ⟨detects_pair r.tail s.tail h.2 a,
      covers_classes h.2 a⟩)⟩

theorem dk_of_exact (h : exactCells p) : p.cellDK := by
  induction p with
  | last b =>
    exact fun a => ⟨fun x y w => ((h a).1 x y).mpr w,(h a).2⟩
  | step b p ih => exact ⟨fun a => (h.1 a).2,ih h.2⟩

end
end WeakUnits.Cells.Native.Tower.Strict
