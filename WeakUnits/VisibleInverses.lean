module
public import WeakUnits.VisibleFactorization

@[expose] public section

/-! # Two recognized labellings of the same diagram represent one object -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff HEquiv)
variable {n : Nat} {P : Space (site n)} {X Z : Pre (theta n)}
    {A : Marking (Disks.globes n) P} {q : Mor P (restrict (site n) X)}
variable {p : Mor P (restrict (site n) Z)}

theorem along {T : Pre (theta n)} {g r : Mor P (restrict (site n) Z)}
    (k : Outer.CompleteSegal Z) (h : Path g r)
    (b : Transform Z T) (l : Outer.CompleteSegal T) :
    Path (g.seq (arrow (site n) b)) (r.seq (arrow (site n) b)) :=
  (paths l _ _).mpr (congrArg ((arrow (site n) b).out P).components ((paths k _ _).mp h))

theorem inverse_law (k : Outer.CompleteSegal X) (l : Outer.CompleteSegal Z)
    (s : Assembly.succeeds A q) {f : Transform X Z} {g : Transform Z X}
    (e : Path (q.seq (arrow (site n) f)) p) (d : Path (p.seq (arrow (site n) g)) q) :
    Theta.Direct.Interval (f.thenMap g) (Transform.id _) :=
  (unique k s _ _).mpr ((paths k _ _).mpr
    (((paths k _ _).mp (along l e g k)).trans ((paths k _ _).mp d)))

theorem isomorphism (k : Outer.CompleteSegal X) (l : Outer.CompleteSegal Z)
    (s : Assembly.succeeds A q) (t : Assembly.succeeds A p) :
    ∃ (f : Transform X Z) (g : Transform Z X),
      Path (q.seq (arrow (site n) f)) p ∧ Path (p.seq (arrow (site n) g)) q ∧
      Theta.Direct.Interval (f.thenMap g) (Transform.id _) ∧
      Theta.Direct.Interval (g.thenMap f) (Transform.id _) := by
  obtain ⟨f,e⟩ := (factors l s p).mpr ((selected s l _).mp t.choose)
  obtain ⟨g,d⟩ := (factors k t q).mpr ((selected t k _).mp s.choose)
  exact ⟨f,g,e,d,inverse_law k l s e d,inverse_law l k t d e⟩

end
end WeakUnits.Cells.Native.Recognition.Visible
