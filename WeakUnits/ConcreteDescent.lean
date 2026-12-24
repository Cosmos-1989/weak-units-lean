module
public import WeakUnits.ShieldedPorts

@[expose] public section

/-! # The measure assertion of the padding lemma in the actual representation category -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

open Theta.Positive.PureSite Native.FreeSource Native.Diagram
open Band Panel Wiring.Address

open Paths
namespace Construction
variable (p : Alphabet.Word (two G)) (M : Nat)

abbrev subject := readDisk (name (widths E) p)
abbrev Ends := Extremes (widths E) (chosen (widths E) (subject p))

variable (s : Ends p)

def amounts := Shield.policy (widths E) (subject p) s.initial s.final M
def substitution := Adjoin.pad (amounts p M s)
abbrev result := (substitution p M s).word (name (widths E) p)

theorem connected (h : Seamless (readDisk p)) : Seamless (subject p) :=
  (erase G).seamless (by unfold subject; rw [← (erase G).disk,forget_name]; exact h)

theorem choose (h : Seamless (readDisk p)) (v : 2 ≤ number (widths E) (readDisk p)) :
    Nonempty (Ends p) :=
  extremes _ (multiple_height _ (connected p h) (by unfold subject; rw [same_branches]; exact v))

theorem preserves (h : Seamless (readDisk p)) : Seamless (readDisk (result p M s)) :=
  (substitution p M s).seamless_image (widths E) (Adjoin.controlled _).unsplit (connected p h)

theorem count :
    number (widths E) (readDisk (result p M s)) = number (widths E) (readDisk p) :=
  ((substitution p M s).number_image (widths E) (Adjoin.controlled _).count
    (subject p)).trans (same_branches _ p)

theorem smaller (h : Seamless (readDisk p)) (v : 2 ≤ number (widths E) (readDisk p))
    {q : Alphabet.Word (two (Adjoin (Tagged G)))}
    (k : Term.Factor (pureNerve (two (Adjoin (Tagged G)))) q (result p M s)) :
    order (rank (widths E) (readDisk q)) (rank (widths E) (readDisk p)) :=
  rank_named_padded _ (Adjoin.controlled (amounts p M s)) h
    (Nat.lt_of_lt_of_le (by decide) v) (Shield.protected_cost _ _ _ s) k

theorem original {q : Alphabet.Word (two (Tagged G))}
    (k : Term.Factor (pureNerve (two (Tagged G))) q (name (widths E) p)) :
    order (rank (widths E) (readDisk q)) (rank (widths E) (readDisk p)) := by
  have t := rank_factor (widths E) k
  rw [rank_named] at t
  exact t

end Construction

end Ribbon

end
end WeakUnits.Cells.Plane
