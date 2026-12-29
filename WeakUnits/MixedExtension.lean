module
public import WeakUnits.MixedEvaluation

@[expose] public section

/-! # The diagonal right Kan extension takes injectively fibrant complete objects to complete objects -/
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

open Prolong.Full.InnerIndex (action_iff rise_spines rise_fibrant)

theorem globular {B : Pre (delta (shape (n+1) r))} {Y : Pre (shape n (r+2))}
    (p : Transform (descend (diagonal n r) B) Y)
    (w : ∀ t, HEquiv (p.val t)) (c : CSS (n+1) r (lane B 0))
    (h : Prolong.Fixed.Globular (rows (C := shape n (r+1)) Y)) :
    Prolong.Fixed.Globular (rows B) := by
  apply detect_constant c
  intro t
  have e : HEquiv ((lane B 0).act ((diagonal n r).map ((shape n (r+1)).last t))) :=
    (action_iff (laneMap p 0) (fun _ => w _) ((shape n (r+1)).last t)).mpr (h t)
  have u {x y : (shape (n+1) r).Obj} (f : (shape (n+1) r).hom x y)
      (a : y = (shape (n+1) r).pt) (l : HEquiv ((lane B 0).act f)) : ConstantAt (lane B 0) x := by
    subst y
    rwa [(shape (n+1) r).unique f] at l
  exact u _ (terminal n r) e

theorem right {Y : Pre (shape n (r+1))} (h : CSS n (r+1) Y) :
    CSS (n+1) r (extend Y) := by
  induction r with
  | zero => exact (first.mp h).complete
  | succ r ih =>
    let F := diagonal n r
    have w := evaluate h.prepared
    have l (i) : CSS (n+1) r (lane (rise F Y) i) :=
      CSS.transfer (ih (h.row i)) (row_injective (rise_fibrant F h.fibrant) i)
        (supply F Y i) (fun s => HEquiv.of_iso (rowIso F Y i s).symm)
    let e := (Prolong.Full.InnerIndex.along F).eval Y
    exact ⟨⟨(diagonal n (r+1)).right_fibrant h.fibrant,
      globular e w (l 0) h.1.zero,rise_spines F h.fibrant h.1.spines⟩,
      (Prolong.Full.InnerIndex.axis_iff F e w (terminal n r)).mpr h.2.1,l⟩

theorem characterization {Y : Pre (shape n (r+1))} :
    CSS n (r+1) Y ↔ Prepared Y ∧ CSS (n+1) r (extend Y) :=
  ⟨fun h => ⟨h.prepared,right h⟩,fun h => of_extension h.1 h.2⟩

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
