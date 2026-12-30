module
public import WeakUnits.VisibleUnitFibres

@[expose] public section

/-! # At every layer the identity actions exist and are compatible with all lower products -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {U : Tower w S n} {Y : B → Pre (theta n)}
open Labels.Joint (individual)
open Labels.Arrays (ProductMarks down_products atom_pairs)

theorem units_of_tests (k : ∀ a, Theta.Direct.Models (Y a)) (q : Family U Y)
    (z : Tests U q) (m : ProductMarks U.marks) : Units U q := by
  induction U with
  | last => trivial
  | step h A V ih =>
    have r := (displayed _ k q z).1
    rw [Tests] at z
    obtain ⟨_,p,e,s⟩ := z
    obtain rfl := (inside_iff q p).mp e
    have t := model_rooms q k
    rw [Units]
    refine ⟨individual q,(inside_iff _ _).mpr rfl,ih t _ s ?_,?_⟩
    · exact down_products (N := V.system) (h := h) m r.admits.closed
    dsimp only
    rw [relation_eq _ t s]
    refine ⟨?_,atom_pairs (Tower.unit_marks h V) m,fun _ x v => identity_iff q k s x v⟩
    intro a x
    obtain ⟨v,g⟩ := r.admits.units a x
    exact ⟨v,(r.weak v).mp g⟩

theorem units (U : Globular n) (X : Pre (theta n)) (k : Theta.Direct.Models X)
    (q : Family U (fun _ => X)) (z : Tests U q) : Units U q :=
  units_of_tests (fun _ => k) q z (fun e => False.elim e)

theorem weak_iff {V : Tower w A.next n} {X : B → Pre (theta (n+1))}
    (q : Family (.step h A V) X) (k : ∀ a, Theta.Direct.Models (X a))
    (z : Tests (.step h A V) q) {a} (x : A.X a) (v : (Labels.atoms V.system).X (bd x x)) :
    let r := (displayed _ k q z).1
    Labels.Arrays.WeakAt (U := (Tower.step h A V).marks) (h := h) (N := V.system)
      (r.admits.closed a) v ↔ Identity q (individual q) x v := by
  refine ((displayed _ k q z).1.weak v).trans (identity_iff q k ?_ x v)
  rw [Tests] at z
  obtain ⟨_,p,e,s⟩ := z
  exact (inside_iff q p).mp e ▸ s

end
end WeakUnits.Cells.Native.Recognition.Visible
