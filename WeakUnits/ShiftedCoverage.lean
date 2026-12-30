module
public import WeakUnits.ShiftedTowers
public import WeakUnits.CanonicalCoverage

@[expose] public section

/-! # The recursive density and top-degree bijection tests restrict to any change of directions -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
variable {B C : Type} {n d e w v : Nat} {S : Signature B d w} {T : Signature C e v}
open Recognition (Covers recognize Recognized)
open Labels.Joint (individual Dense)
open Tower
def labels {V : Tower v T n} {Z : C → Pre (theta n)}
    (f : Shift S T) (b : d+n ≤ w) (p : Recognition.Family V Z) :
    Recognition.Family (f.cut V b).obj (fun a => Z (f.wall a)) :=
  fun a => ((f.cut V b).iso.forward a).seq (p _)

section
variable (f : Shift S T) {L : Layer T} {V : Tower v L.next n} {j : e < v}
    {Z : C → Pre (theta (n+1))} (p : Recognition.Family (.step j L V) Z)

theorem lower_labels (b : d+(n+1) ≤ w) :
    individual (labels f b p) = labels (f.next L) (by omega) (individual p) := by
  apply funext
  intro a
  apply Mor.ext
  intro t m u
  apply Subtype.ext
  exact congrArg (((p (f.wall a.wall)).val (susp t)).app (m := m))
    ((((f.next L).cut V (by omega)).iso).bead (x := t) (b := a) u)

end

theorem covers (f : Shift S T) {V : Tower v T n} {Z : C → Pre (theta n)}
    {p : Recognition.Family V Z} (b : d+n ≤ w) (k : Covers V p) :
    Covers (f.cut V b).obj (labels f b p) := by
  induction V generalizing B d with
  | last L => exact fun a => k (f.wall a)
  | @step C e n T j L V ih =>
    refine ⟨fun a => k.1 (f.wall a),?_⟩
    have r := ih (f.next L) (by omega) k.2
    rw [← lower_labels f p b] at r
    exact r

end
end WeakUnits.Cells.Native.Shift
