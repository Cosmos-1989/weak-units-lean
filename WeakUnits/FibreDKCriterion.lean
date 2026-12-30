module
public import WeakUnits.FibreFunctoriality
public import WeakUnits.AutomaticUnitPreservation

@[expose] public section

/-! # The recursive DK test using actual arrows between the smaller hom models -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
noncomputable section
namespace Homs
variable {C : Type} {n e v : Nat} {T : Signature C e v} {L : Layer T}
    {V : Tower v L.next n} {j : e < v} {a : C} {x y z l : L.X a}
    (r : (Tower.step j L V).Recursive) (b : e+1+n ≤ v) {X Y : Model n}
variable {D : Type} {R : Signature D e v} {K : Layer R} {W : Tower v K.next n}
    {f : FaceMap T R} {p : Step f L K} {q : Tower.Strict p.next V W}
    (s : (Tower.step j K W).Recursive) (m : q.Marked)
open Tower (Strict)
open Tower.Coord (equivalent related)

theorem local_criterion :
    q.DK ↔ ∃ u : q.Marked, ∀ a (x y : L.X a), (action r b s u x y).read.DK := by
  constructor
  · intro t
    let m := Strict.marked_of_dk r.tail s.tail t
    exact ⟨m,fun _ x y => (dk r b s m x y).mpr
      ((Strict.criterion r.tail s.tail m).mpr t (bd x y))⟩
  rintro ⟨m,d⟩
  apply (Strict.criterion r.tail s.tail m).mp
  exact fun ⟨_,x,y⟩ => (dk r b s m x y).mp (d _ x y)

theorem criterion :
    (Strict.step (h := j) p q).DK ↔
      (∀ a y, ∃ x, equivalent (Tower.step j K W) (f.map a) (p.val a x) y) ∧
      ∃ u : q.Marked, ∀ a (x y : L.X a), (action r b s u x y).read.DK := by
  rw [Strict.DK,related s]
  exact and_congr Iff.rfl (local_criterion r b s)

theorem cell_criterion :
    (Strict.step (h := j) p q).cellDK ↔
      (∀ a y, ∃ x, equivalent (Tower.step j K W) (f.map a) (p.val a x) y) ∧
      ∃ u : q.Marked, ∀ a (x y : L.X a), (action r b s u x y).read.DK :=
  (Strict.dk_cells s _).symm.trans (criterion r b s)

end Homs
end
end WeakUnits.Cells.Native.Shift
