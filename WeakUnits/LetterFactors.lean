module
public import WeakUnits.HorizontalFactors

@[expose] public section

/-! # A generator occurs exactly when its globe is the whole word or an iterated factor -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Native.String Family.Mark
namespace Footprint
variable {G : U.Ends → Type} {x y z : Tile G} {p q : Alphabet.Word (two G)}

open Paths
variable {α : Sigma G}

def seen (α : Sigma G) (x : Tile G) :=
  (letters₂ G).letter α = disk x ∨ Term.Factor (pureNerve (two G)) ((letters₂ G).letter α) (disk x)

theorem pass (e : Term.Direct (pureNerve (two G)) (disk x) (disk y)) (h : seen α x) :
    seen α y := by
  right
  rcases h with h|h
  · rw [h]; exact .single e
  exact .tail h e

theorem occurs (t : Paths.Present x α) : seen α x := by
  revert t
  refine Tile.induction (F := fun x => Paths.Present x α → seen α x) ?_ ?_ ?_ x
  · intro w g h
    unfold Paths.Present at h
    rw [Weight.single,mark_single α ⟨w,g⟩] at h
    split at h
    · next e => subst α; exact .inl rfl
    exact (Nat.lt_irrefl 0 h).elim
  · intro x y z p l r h
    have q := horizontal p
    exact ((present_sum p).mp h).elim (fun v => pass q.1 (l v)) (fun v => pass q.2 (r v))
  intro x y z p l r h
  have q := vertical p
  exact ((present_sum p).mp h).elim (fun v => pass q.1 (l v)) (fun v => pass q.2 (r v))

theorem present_letter (a : Sigma G) : Paths.Present (readDisk ((letters₂ G).letter a)) a :=
  Nat.lt_of_lt_of_eq Nat.zero_lt_one (mark_self a).symm

theorem from_factor (t : Term.Factor (pureNerve (two G)) ((letters₂ G).letter α) p) :
    Paths.Present (readDisk p) α :=
  Nat.lt_of_lt_of_le (present_letter _) (through_factors _ t)

theorem iff_factor (n : ¬ (letters₂ G).generated p) :
    Paths.Present (readDisk p) α ↔
      Term.Factor (pureNerve (two G)) ((letters₂ G).letter α) p := by
  refine ⟨fun h => ?_,from_factor⟩
  have t := occurs h
  unfold seen at t
  rw [disk_read] at t
  exact t.resolve_left (fun e => n ⟨_,e⟩)

end Footprint

end
end WeakUnits.Cells.Plane
