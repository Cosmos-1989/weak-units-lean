module
public import WeakUnits.SubstituteStrip

@[expose] public section

/-! # Lifting all rows in an initial subinterval of a string -/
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

structure Prefix (f : Subst G K) (r : Strip K X) (l : Nat) (w : l < Shape.len X) (x : Tile G) where
  part : Nat → Tile G
  projects : ∀ k (h : k ≤ l), f.act (part k) = boxes r ⟨k,Nat.lt_of_le_of_lt h w⟩
  link : ∀ k, k < l → (part k).tgt = (part (k+1)).src
  stop : (part l).tgt = x.tgt
  total : ∀ s : Strip G X, (∀ k (h : k ≤ l), boxes s ⟨k,Nat.lt_of_le_of_lt h w⟩ = part k) →
    portion s (Nat.zero_lt_succ l) w = x

namespace Prefix
variable {r : Strip K X} {w : l < Shape.len X}

def start (w : 0 < Shape.len X) (p : f.act x = boxes r ⟨0,w⟩) : Prefix f r 0 w x where
  part _ := x
  projects k h := by obtain rfl := Nat.eq_zero_of_le_zero h; exact p
  link _ q := (Nat.not_lt_zero _ q).elim
  stop := rfl
  total s q := (portion_one _ w).trans (q _ (Nat.le_refl _))

def next (R : Prefix f r l w x) (m : l+1 < Shape.len X)
    (e : f.act y = boxes r ⟨l+1,m⟩) (q : Vt x y z) : Prefix f r (l+1) m z where
  part j := if j ≤ l then R.part j else y
  projects j h := by
    by_cases b : j ≤ l
    · rw [ite_eq_left b]
      exact R.projects j b
    rw [ite_eq_right b]
    obtain rfl : j = l+1 := by omega
    exact e
  link j h := by
    rw [ite_eq_left (Nat.le_of_lt_succ h)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|p
    · rw [ite_eq_right (Nat.not_succ_le_self _)]
      exact R.stop.trans q.vertical.2.1
    rw [ite_eq_left (show j+1 ≤ l from p)]
    exact R.link j p
  stop := by
    rw [ite_eq_right (Nat.not_succ_le_self _)]
    exact q.vertical.2.2.symm
  total s act := by
    have a := R.total s (fun j h => (act _ (Nat.le_succ_of_le h)).trans (ite_eq_left h))
    have b := (act _ (Nat.le_refl _)).trans (ite_eq_right (Nat.not_succ_le_self _))
    have k := portion_last s (Nat.zero_lt_succ l) m
    rw [a,b] at k
    exact k.unique q

end Prefix

include H in
theorem lift_prefix (r : Strip K X) (l : Nat) (w : l < Shape.len X)
    (e : f.act x = portion r (Nat.zero_lt_succ l) w) (g : good x) :
    Nonempty (Prefix f r l w x) := by
  induction l generalizing x with
  | zero => exact ⟨.start w (e.trans (portion_one _ w))⟩
  | succ l ih =>
    have k := portion_last r (Nat.zero_lt_succ l) w
    rw [← e] at k
    obtain ⟨a,b,p,h,q⟩ := H.exists_pair k g
    obtain ⟨v⟩ := ih _ h (H.closed p g).1
    exact ⟨v.next w q p⟩

end Lifts

end Subst

end
end WeakUnits.Cells.Plane
