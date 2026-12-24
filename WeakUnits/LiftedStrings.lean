module
public import WeakUnits.LiftedPrefixes

@[expose] public section

/-! # Binary lifting implies unique lifting of whole vertical subdivisions -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band
variable {G K L : U.Ends → Type}

namespace Subst
variable (f : Subst G K) {x y z : Tile G}

open Panel
variable {X : (theta 1).Obj} {P Q : Profile 1} {R : Profile 2}
    {s t : Strip G X} {l m u : Nat} {p : Alphabet.Word (two G)}

variable {f : Subst G K} {good : Tile G → Prop}
namespace Lifts
variable (H : f.Lifts good)

include H

theorem prefix_unique (l : Nat) (w : l < Shape.len X)
    (e : portion s (Nat.zero_lt_succ l) w = portion t (Nat.zero_lt_succ l) w)
    (v : good (portion s (Nat.zero_lt_succ l) w)) (u : f.strip s = f.strip t) :
    ∀ j (h : j ≤ l), boxes s ⟨j,Nat.lt_of_le_of_lt h w⟩ = boxes t ⟨j,Nat.lt_of_le_of_lt h w⟩ := by
  induction l with
  | zero =>
    rw [portion_one,portion_one] at e
    intro j h
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact e
  | succ l ih =>
    have p := portion_last s (Nat.zero_lt_succ l) w
    have q := portion_last t (Nat.zero_lt_succ l) w
    rw [← e] at q
    obtain ⟨a,b⟩ := H.unique p q v
      (by rw [← f.on_portion,← f.on_portion,u])
      (by rw [← f.on_boxes,← f.on_boxes,u])
    intro j h
    rcases Nat.eq_or_lt_of_le h with rfl|k
    · exact b
    exact ih _ a (H.closed p v).1 j (Nat.le_of_lt_succ k)

theorem strip_unique {s t : Strip G P.shape} (e : result P s = result P t)
    (v : good (result P s)) (u : f.strip s = f.strip t) : s = t := by
  have g := P.positive
  have b : P.outer.len-1 < P.outer.len := by omega
  have p (s : Strip G P.shape) (l) (w : l < P.outer.len) (k : l+1 = P.outer.len) :
      portion s (Nat.zero_lt_succ l) w = result P s := by
    have c (n) (v : 0 < n) (w : n ≤ P.outer.len) (k : n = P.outer.len) :
        portion s v w = result P s := by subst n; rfl
    exact c _ _ _ k
  have r := p s _ b (by omega)
  have a := p t _ b (by omega)
  apply Band.ext g
  intro i
  exact H.prefix_unique _ b (r.trans (e.trans a.symm)) (r.symm ▸ v) u i.val
    (Nat.le_sub_one_of_lt i.isLt)

theorem strip_exists (r : Strip K P.shape) (e : f.act x = result P r) (v : good x) :
    ∃ s : Strip G P.shape, result P s = x ∧ f.strip s = r := by
  have g := P.positive
  have b : P.outer.len-1 < P.outer.len := by omega
  have p {L : U.Ends → Type} (s : Strip L P.shape) (n) (v : 0 < n) (w : n ≤ P.outer.len)
      (k : n = P.outer.len) : portion s v w = result P s := by subst n; rfl
  obtain ⟨q⟩ := H.lift_prefix r _ b (e.trans (p r _ _ _ (by omega)).symm) v
  let a : Band.Family (last G) P.outer := fun j => q.part j.val
  have j : Linked a := fun l w => q.link l (by omega)
  obtain ⟨s,t⟩ := Band.build g a j
  refine ⟨s,(p s _ _ b (by omega)).symm.trans (q.total s (fun k h => t _)),Band.ext g ?_⟩
  intro i
  exact (congrArg f.act (t i)).trans (q.projects i.val (Nat.le_sub_one_of_lt i.isLt))

end Lifts

end Subst

end
end WeakUnits.Cells.Plane
