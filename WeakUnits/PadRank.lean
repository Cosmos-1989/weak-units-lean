module
public import WeakUnits.ImageSeams

@[expose] public section

/-! # Rank control for naming and for padding with a protected optimal route -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

variable {K : U.Ends → Type} {T : Type}

open Theta.Positive.PureSite Native.FreeSource Native.Diagram
open Band Panel Wiring.Address

theorem reads_rename (u : ∀ w, G w → K w) :
    Computes D (bits D G) (Subst.rename u) (bits D K) := by
  intro w g
  change reads D (bits D K) (Tile.symbol (u w g)) = _
  funext i j r
  apply propext
  rw [reads_gen,reads_gen]
  rfl

theorem rank_named (p : Alphabet.Word (two G)) :
    rank D (readDisk (name D p)) = rank D (readDisk p) := by
  have q : price D ((erase G).act (readDisk (name D p))) = price D (readDisk (name D p)) :=
    price_exact D (reads_rename D (G := Tagged G) (fun _ t => t.1)) (branches_erase D _)
  rw [← (erase G).disk,forget_name] at q
  rw [rank,rank,same_branches,same_area,q]

structure Controlled (f : Subst G K) (c : Code G Nat) : Prop where
  unsplit : f.Unsplit
  count : ∀ {w} (g : G w), number D (f.act (Tile.symbol g)) = number D (Tile.symbol g)
  matchCode : Computes D c f (bits D K)
  total : SameDepth D c

def Protected (x : Tile G) (c : Code G Nat) : Prop :=
  charge ((chosen D x).flatMap c) ≤ cost D (chosen D x)

variable {f : Subst G K} {c : Code G Nat} {p : Alphabet.Word (two G)}

theorem rank_padded (e : Controlled D f c) (s : Seamless (readDisk p))
    (b : 0 < number D (readDisk p)) (h : Protected D (readDisk p) c)
    {q : Alphabet.Word (two K)} (v : Term.Factor (pureNerve (two K)) q (f.word p)) :
    order (rank D (readDisk q)) (rank D (readDisk p)) := by
  have a := f.number_image D e.count (readDisk p)
  have l := price_image D e.matchCode e.total a h
  exact rank_after D _ v (f.seamless_image D e.unsplit s) (a.symm ▸ b) a l

theorem rank_named_padded {f : Subst (Tagged G) K} {c : Code (Tagged G) Nat}
    (e : Controlled D f c) (s : Seamless (readDisk p)) (b : 0 < number D (readDisk p))
    (h : Protected D (readDisk (name D p)) c)
    {q : Alphabet.Word (two K)} (v : Term.Factor (pureNerve (two K)) q (f.word (name D p))) :
    order (rank D (readDisk q)) (rank D (readDisk p)) := by
  have t : Seamless (readDisk (name D p)) := (erase G).seamless
    (by rw [← (erase G).disk,forget_name]; exact s)
  have r := rank_padded D e t (by rw [same_branches]; exact b) h v
  rw [rank_named] at r
  exact r


end Paths

end
end WeakUnits.Cells.Plane
