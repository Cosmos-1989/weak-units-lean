module
public import WeakUnits.MixedDetection

@[expose] public section

/-! # Evaluation of the right Kan extension at all mixed indices, before the outer completeness test -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat} {V : Wide D} {W : Wide C}

variable {Y : Pre (shape n (r+1))}

abbrev extend (Y : Pre (shape n (r+1))) := (diagonal n r).rightObj Y

structure Prepared (Y : Pre (shape n (r+1))) : Prop extends Regular (C := shape n r) Y where
  layers : ∀ i, CSS n r (lane (C := shape n r) Y i)

theorem CSS.prepared (h : CSS n (r+1) Y) : Prepared Y :=
  ⟨h.1,h.2.2⟩

theorem evaluate (h : Prepared Y) : ∀ x, HEquiv (((diagonal n r).eval Y).val x) := by
  induction r with
  | zero => exact h.toRegular.counit
  | succ r ih =>
    rintro ⟨i,t⟩
    have u : CSS n (r+1) (lane (C := shape n (r+1)) Y i) := h.layers i
    exact (HEquiv.of_iso (rowIso (diagonal n r) Y i ((diagonal n r).obj t))).comp
      (ih u.prepared t)


theorem of_extension (h : Prepared Y) (k : CSS (n+1) r (extend Y)) : CSS n (r+1) Y :=
  forward k h.injective ((diagonal n r).eval Y) (evaluate h)

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
