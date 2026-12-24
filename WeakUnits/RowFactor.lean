module
public import WeakUnits.RowInsertion

@[expose] public section

/-! # Realizing the canonical cut by one additional row -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}


variable {G : U.Ends → Type} {X : (theta 1).Obj}

variable {P Q R : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

open Insertion
open Interval
variable {i : Fin P.outer.len} {k : Nat} {W : Weight G} {b : Bool}

namespace Insert
variable {v w : Broadened G P}

open Focus
variable (W : Weight G) (b : Bool)

theorem unique (p : erase i v = erase i w) (q : pos i v = pos i w)
    (h : holds W b (result P (erase i w))) (r : pos i w = index W b (result P (erase i w))) :
    v = w := by
  have e := crosses i w
  rw [r] at e
  obtain ⟨⟨a,_⟩,c⟩ := in_row W b h e
  have j := halves i v
  rw [p] at j
  have l := left_coord i v
  rw [p,q,r,← c] at l
  have m := left_coord i w
  rw [r,← c] at m
  have u := Focus.unique W b a j (halves i w) (Nat.add_left_cancel l.symm) (Nat.add_left_cancel m.symm)
  exact same p u.1 u.2

theorem make (h : holds W b (result P s)) (q : Crosses s i (index W b (result P s))) :
    ∃ v : Broadened G P, erase i v = s ∧ pos i v = index W b (result P s) := by
  obtain ⟨d,c⟩ := in_row W b h q
  obtain ⟨a,l,p,k⟩ := Focus.split W b d
  obtain ⟨v,e,f,_⟩ := split_at (N := last G) (X := P.outer) (h := by decide) (i := i)
    (s := s) p
  have j : erase (G := G) (P := P) i v = s := e
  have g : boxes (G := G) (X := (longer P).shape) v (front i) = a := f
  refine ⟨v,j,?_⟩
  rw (config := {transparency := .default}) [left_coord (P := P) i v,j,g,k]
  exact c

theorem exists_insert (h : inside W b (result P s)) (q : ¬ Shows (index W b (result P s)) s) :
    ∃ i, ∃ v : Broadened G P, erase i v = s ∧ pos i v = index W b (result P s) := by
  obtain ⟨i,l⟩ := missing _ q _ (Nat.le_refl _) (Nat.lt_of_lt_of_eq h.2.2 (end_level (P := P) s).symm)
  exact ⟨i,make W b h.1 l⟩

end Insert

end Band

end
end WeakUnits.Cells.Plane
