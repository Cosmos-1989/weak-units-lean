module
public import WeakUnits.StrictTypedReadings

@[expose] public section

/-! # Sequential histories and occurrence orders for internal cells -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad Rewriting.Computad.Occurrences
open Interval.Enriched.Boundary (Based)
open Interval.Stack (Label)
open Rewriting.Strict3 (Sheet)
noncomputable section
variable (P : Internal.Computad)

open Rewriting (Path Path3 Cell Cell3 History Steps3)

def Runs₂ (a : (cells 3 2).obj P.H) (l : History P.syntax₂) : Prop :=
  ∃ p h, P.realize₂ (x := (P.planar a).src) (y := (P.planar a).dst) p h = a ∧ p.steps = l

def Runs₃ (a : (cells 3 3).obj P.T) (l : Steps3 P.syntax₃) : Prop :=
  ∃ p h, P.realize₃ (x := (P.spatial a).src) (y := (P.spatial a).dst) p h = a ∧ p.steps = l

theorem runs_plane (a : (cells 3 2).obj P.H) (l : History P.syntax₂) :
    P.Runs₂ a l ↔ (P.planar a).principal.val.Presents l := by
  constructor
  · rintro ⟨p,h,e,rfl⟩
    have g := P.pack₂_inj (e.trans (P.pack₂_read a).symm)
    exact ⟨p,congrArg Subtype.val g.symm,rfl⟩
  rintro ⟨p,e,rfl⟩
  have h := (P.planar a).principal.property
  rw [e] at h
  exact ⟨p,h,(congrArg P.pack₂ (Subtype.ext e.symm)).trans (P.pack₂_read a),rfl⟩

theorem runs_volume (a : (cells 3 3).obj P.T) (l : Steps3 P.syntax₃) :
    P.Runs₃ a l ↔ Rewriting.Computad.Reading (P.spatial a).principal l :=
  ⟨fun ⟨p,h,e,t⟩ => ⟨p,h,P.pack₃_inj (e.trans (P.pack₃_read a).symm),t⟩,
    fun ⟨p,h,e,t⟩ => ⟨p,h,(congrArg P.pack₃ e).trans (P.pack₃_read a),t⟩⟩

abbrev top (a : (cells 3 3).obj P.T) := (P.spatial a).principal

theorem volume_positive (a : (cells 3 3).obj P.T) :
    ¬ Old 3 P.k a ↔ P.top a ≠ P.C.id₃ (P.C.src (P.top a)) := by
  rw [← P.genuine_volume,P.partitions.old₃,genuine,Nat.pos_iff_ne_zero]
  rfl

theorem idle (a : (cells 3 3).obj P.T) :
    Old 3 P.k a ↔ ∀ _ : E (P.top a), False := by
  rw [← (schedule (P.top a)).idle]
  exact Classical.not_not.symm.trans
    ((not_congr (P.volume_positive a)).trans Classical.not_not)

theorem theorem_3_2 (a : (cells 3 3).obj P.T) :
    Schedule (P.top a) ∧ (∀ l, P.Runs₃ a l ↔
      ∃ w, run (P.top a) w l ∧ ∀ u, run (P.top a) u l → u = w) ∧
      (¬ Old 3 P.k a → Flags (P.top a)) :=
  let t := schedule (P.top a)
  ⟨t,fun l => (P.runs_volume a l).trans (t.histories l),
    fun h => t.flags ((P.volume_positive a).mp h)⟩

end
end WeakUnits.StrictTower.Globes.Internal.Computad
