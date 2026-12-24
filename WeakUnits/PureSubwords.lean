module
public import WeakUnits.LabelledFragments

@[expose] public section

/-! # Proper factors of a connected word lie in a proper vertical factor -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

open Native.Diagram Theta.Positive.PureSite Native.FreeSource
variable {p q : Alphabet.Word (two G)}

namespace Fragment

theorem extracted (s : Label G Y) (f : (theta 2).hom X.shape Y.shape) (h : (site 2).has f) :
    Subword (product (restrict (X := X) (Y := Y) f h s)) (product s) := by
  let a := (two G).comp _ f X.pos h s.val
  have e : product (restrict (X := X) (Y := Y) f h s) = readDisk
      (((two G).pull _ ((site 2).comp X.pos h)).val _ s.val) := congrArg readDisk a
  rw [e]
  exact globe s _ _

theorem direct (h : PureSite.Term.Direct (pureNerve (two G)) q p) :
    Subword (readDisk q) (readDisk p) := by
  cases h with
  | @part x y u v s f =>
    cases x with
    | none => exact (u trivial).elim
    | some x =>
      cases y with
      | none => exact (v trivial).elim
      | some y =>
        exact extracted (G := G) (X := asProfile u) (Y := asProfile v)
          ⟨PUnit.unit,s⟩ f.val f.property

theorem factor (h : PureSite.Term.Factor (pureNerve (two G)) q p) :
    Subword (readDisk q) (readDisk p) := by
  induction h with
  | single h => exact direct h
  | tail _ h ih => exact ih.trans (direct h)

theorem less (h : PureSite.Term.Factor (pureNerve (two G)) q p) :
    area (readDisk q) < area (readDisk p) := by
  induction h with
  | single h => exact area_decrease h
  | tail _ h ih => exact Nat.lt_trans ih (area_decrease h)

theorem proper_vertical (h : PureSite.Term.Factor (pureNerve (two G)) q p)
    (k : Seamless (readDisk p)) :
    ∃ x y, Vt x y (readDisk p) ∧ (Subword (readDisk q) x ∨ Subword (readDisk q) y) :=
  ((factor h).decompose k).resolve_left
    (fun e => Nat.ne_of_lt (less h) (congrArg area e))

theorem connected_factor {D : Widths U} (h : PureSite.Term.Factor (pureNerve (two G)) q p)
    (k : diagram D p) :
    ∃ x y, Vt x y (readDisk p) ∧ (Subword (readDisk q) x ∨ Subword (readDisk q) y) :=
  proper_vertical h ((Ports.connected_iff D _).mp k)

end Fragment

end Panel

end
end WeakUnits.Cells.Plane
