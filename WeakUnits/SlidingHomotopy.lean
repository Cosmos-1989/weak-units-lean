module
public import WeakUnits.SlidingComparison

@[expose] public section

/-! # A labelled displacement gives a simplicial nullhomotopy on the actual presentations -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
open Band
namespace Panel
open Stage Interval
variable {G K : U.Ends → Type} {x y z : Tile G} {n k i j l m r : Nat}

variable {f : Subst G K}

namespace Division
variable (d : Division x) (s : Slide f x)

open Bar Pasting

theorem slide_step (i : Nat) :
    Homotopic (induced (sweep s (.point (i+1)))) (induced (sweep s (.point i))) :=
  .trans (.step (sweep_change s (Window.to_both (i+1))).path)
    (.symm (.step (sweep_change s (Window.next i)).path))

theorem slide_to (i : Nat) :
    Homotopic (induced (sweep s (.point i)))
      (induced (fix (K := category (f.act x)) (category x) (d.cuts.cone s).realize)) := by
  induction i with
  | zero => exact .trans (.step (sweep_change s (Window.to_both 0)).path) (.symm (.step (d.end_change s).path))
  | succ i ih => exact (slide_step s i).trans ih

end Division

open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Presentation presentations)
open Picture
variable {p : Alphabet.Word (two G)}
namespace Slide
variable (s : Slide f (readDisk p))

open Bar Pasting

theorem nontrivial (D : Widths U) (x : Tile G) : number D x ≤ area x := by
  refine Tile.induction (F := fun x => number D x ≤ area x) ?_ ?_ ?_ x
  · intro w g
    change (if D.len (Tile.symbol g).src = 1 ∧ D.len (Tile.symbol g).tgt = 1 then 0 else 1) ≤ 1
    split <;> omega
  all_goals
    intro a b c h u v
    rw [number_add D h,← Weight.total c,(Weight.all G).add h,Weight.total,Weight.total]
    exact Nat.add_le_add u v

include s in
theorem contracts (h : Seamless (readDisk p)) (q : Seamless (f.act (readDisk p)))
    (v : ¬ (letters₂ G).generated p) :
    ∃ j, Homotopic (induced (Term.change f.nerve p))
      (induced (fix (K := presentations (f.word p)) (presentations p) j)) := by
  obtain ⟨u,_⟩ := connected₂ G p v
  let d : Division (readDisk p) := (source h).obj u
  let a := (d.cuts.cone s).realize
  let F := source h
  let L := target (f.word p)
  refine ⟨L.obj a,?_⟩
  rw [s.start_eq h q]
  refine ((d.slide_to s (area (readDisk p))).pre (induced F) |>.post (induced L)).trans ?_
  exact .of_eq (Pasting.Map.ext fun r =>
    Bar.String.ext (fun _ _ => rfl) (fun _ _ _ _ => heq_of_eq (L.one a)))

include s in
theorem contracts_large (q : Seamless (f.act (readDisk p)))
    (D : Widths U) (k : 2 ≤ number D (readDisk p)) :
    ∃ j, Homotopic (induced (Term.change f.nerve p))
      (induced (fix (K := presentations (f.word p)) (presentations p) j)) := by
  apply s.contracts (f.seamless q) q
  intro e
  have := area_generated.mp e
  have := nontrivial D (readDisk p)
  omega

end Slide

end Panel

end
end WeakUnits.Cells.Plane
