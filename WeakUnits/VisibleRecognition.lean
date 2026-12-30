module
public import WeakUnits.VisibleInverses

@[expose] public section

/-! # Recognition by recursive component tests on positive labellings -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {U : Tower w S n} {Y : B → Pre (theta n)}
variable {Z : B → Pre (theta n)}

theorem succeeds (k : ∀ a, Theta.Direct.Models (Y a)) (q : Family U Y)
    (z : Tests U q) (a : B) : Assembly.succeeds (U.marks a) (q a) :=
  (Assembly.realized_iff _ _ (complete (k a))).mp
    (((recognize (fun a => complete (k a)) (fun a => top (k a))
      ((tests_iff _ _).mp z)).presents (fun a => complete (k a))).1 a)

/-- The marking and an equivalence out of the completed realization are derived. -/
theorem lemma_8_1 (U : Tower w S n) (k : ∀ a, Theta.Direct.Models (Y a))
    (q : Family U Y) (z : Tests U q) : ∀ a, Universal (q a) :=
  fun a => universal (succeeds k q z a)

theorem lifts (U : Tower w S n) (k : ∀ a, Theta.Direct.Models (Y a))
    (q : Family U Y) (z : Tests U q) (a : B)
    (T : Pre (theta n)) (c : Theta.Direct.Segal T) (d : Theta.Direct.Axes n T) :
    (∀ p : Mor (U.nerve a) (restrict (site n) T),
      (∃ f : Transform (Y a) T, Path ((q a).seq (arrow (site n) f)) p) ↔ Keeps (q a) p.plain) ∧
    ∀ f g : Transform (Y a) T, Theta.Direct.Interval f g ↔
      Path ((q a).seq (arrow (site n) f)) ((q a).seq (arrow (site n) g)) :=
  ⟨factors ((Theta.Direct.complete_iff _).mp ⟨c,d⟩) (succeeds k q z a),
   unique ((Theta.Direct.complete_iff _).mp ⟨c,d⟩) (succeeds k q z a)⟩

theorem compare (U : Tower w S n) (k : ∀ a, Theta.Direct.Models (Y a))
    (l : ∀ a, Theta.Direct.Models (Z a))
    (q : Family U Y) (p : Family U Z) (z : Tests U q) (v : Tests U p) (a : B) :
    ∃ (f : Transform (Y a) (Z a)) (g : Transform (Z a) (Y a)),
      Path ((q a).seq (arrow (site n) f)) (p a) ∧ Path ((p a).seq (arrow (site n) g)) (q a) ∧
      Theta.Direct.Interval (f.thenMap g) (Transform.id _) ∧
      Theta.Direct.Interval (g.thenMap f) (Transform.id _) :=
  isomorphism (complete (k a)) (complete (l a)) (succeeds k q z a) (succeeds l p v a)

end
end WeakUnits.Cells.Native.Recognition.Visible
