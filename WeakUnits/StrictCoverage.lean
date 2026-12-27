module
public import WeakUnits.RecognitionFibres

@[expose] public section

/-! # Coverage of all changes and all generating loops from the two rectangular tests -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison

open AtThree (truncate)
open Native.String (bead point)
open Thicken (front raise)
variable {R : Pre (siteCat 4)} {G : U.Ends → Type}

namespace StrictSide
variable (f : StrictSide U R)

theorem covers (h : AtThree.Coverage f.label) : f.replacements.Covers := by
  intro w x y t l r
  have u := h.cubes_at (bd x (f.meaning w y))
  obtain ⟨a,z⟩ := u.at_value t
    (Prod.ext (l.trans (f.letter_value w x)) (r.trans (f.disk_value w y)))
  refine ⟨a,?_⟩
  exact (Pasting.Arc.Rel.of_eq (f.change_value w x y a)).trans (FixedCells.fixed z)

variable (F : Fin 2 → StrictSide U R)

def valuesOf : Values U (Presents.lower₂ R) :=
  ⟨fun j => (F j).letters,fun j => (F j).images⟩

open PathCode Ribbon
variable {E : (objects O).Ends → Type} (F : Fin 2 → StrictSide (paths E) R)

abbrev edgeValue (j) (e : Sigma E) := (F j).wire.val _ (edge e).val

theorem low_wire (j) (e : Sigma E) :
    (valuesOf F).wire j e = AtThree.edge (F j).label₃ (edgeValue F j e) := by
  apply congrArg (@(F j).label₃.app (Fold.small Fold.Top.short))
  refine Native.String.ext ?_ ?_
  · intro i hi
    cases i <;> rfl
  intro i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  apply heq_of_eq
  refine Native.String.ext ?_ (fun j => Fin.elim0 j)
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
  rfl

theorem loops (h : ∀ j, AtThree.Coverage (F j).label) : (valuesOf F).CoversLoops := by
  intro j e t d
  have face (i : Bool) : ((Presents.lower₂ R).act (Fold.face diskPair i)).app t =
      AtThree.edge (F j).label₃ (edgeValue F j e) :=
    (Site.Label.at_eq d _ (Fold.side diskPair i)).trans
      ((Fold.diagonal_value diskPair _ i).trans (low_wire F j e))
  have u := (h j).planes_at (bd (edgeValue F j e) (edgeValue F j e))
  obtain ⟨a,z⟩ := u.at_value t (Prod.ext (face false) (face true))
  refine ⟨a,Pasting.Arc.Rel.symm ?_⟩
  exact (Pasting.Arc.Rel.of_eq ((F j).letter_value (loop e) a)).trans (FixedCells.fixed z)

end StrictSide

end Comparison

end
end WeakUnits.Cells.Plane
