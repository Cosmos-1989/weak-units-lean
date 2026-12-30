module
public import WeakUnits.VisibleUniversal

@[expose] public section

/-! # Factorization into any complete target and uniqueness up to a presheaf homotopy -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff HEquiv)
variable {n : Nat} {P : Space (site n)} {X Z : Pre (theta n)}
    {A : Marking (Disks.globes n) P} {q : Mor P (restrict (site n) X)}
variable (k : Outer.CompleteSegal Z) (s : Assembly.succeeds A q)
include k

theorem paths (p r : Mor P (restrict (site n) Z)) :
    Path p r ↔ (P.maps (restrict (site n) Z)).cls p.plain =
      (P.maps (restrict (site n) Z)).cls r.plain :=
  path_iff p r ((Forms.thetaForms n).restrict_fibrant k.fibrant.injective)

include s

theorem factors (p : Mor P (restrict (site n) Z)) :
    (∃ f : Transform X Z, Path (q.seq (arrow (site n) f)) p) ↔ Keeps q p.plain := by
  constructor
  · rintro ⟨f,e⟩
    exact keeps_of_factor f.plain ((paths k _ _).mp e)
  intro e
  obtain ⟨m,j⟩ := s
  obtain ⟨b,d⟩ := (j Z k).onto ⟨p.plain,valid_of_keeps m e⟩
  rw [← Transform.plain_forget b] at d
  exact ⟨Transform.forget b,(paths k _ _).mpr (congrArg (A.valid Z).incl.components d)⟩

theorem unique (f g : Transform X Z) :
    Theta.Direct.Interval f g ↔
      Path (q.seq (arrow (site n) f)) (q.seq (arrow (site n) g)) := by
  rw [Theta.Direct.Interval.iff_related k.fibrant.injective,paths k]
  refine ⟨fun e => restrict_related e q,?_⟩
  intro d
  obtain ⟨m,j⟩ := s
  apply (j Z k).one
  apply Pasting.ComponentsOf.Closed.one (S := A.valid Z) (fun e => A.components e)
  exact d

end
end WeakUnits.Cells.Native.Recognition.Visible
