module
public import WeakUnits.NativeBead
public import WeakUnits.SelectedBinary

@[expose] public section

/-! # The two short legs of an elementary pasting diagram -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

variable {N : System A.next W} {M : System A'.next W} {h : d < directions}

namespace String
variable {l m u : Nat}

open Family.Mark
variable {u v w : A.X a} (s : Cells.Hom (N.atShape x) u v) (t : Cells.Hom (N.atShape x) v w)

def bin : String N a (rep x 2) where
  node k _ := if k = 0 then u else if k = 1 then v else w
  cell := Fin.cases s (Fin.cases t (fun j => Fin.elim0 j))

variable (h : d < directions)
theorem fst :
    (bin (N := N) s t).along h (leg x .fst) (positive_leg W _ _) = bead (N := N) s := by
  refine ext ?_ ?_
  · intro k l
    cases k with
    | zero => rfl
    | succ k =>
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ l)
      rfl
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine heq_of_eq (((bin (N := N) s t).singleton h (l := 0) (by change _ ≤ 2; decide)
    (picked (leg x .fst) (positive_leg W _ _) (0 : Fin 1))).trans ?_)
  exact N.unit s

theorem snd :
    (bin (N := N) s t).along h (leg x .snd) (positive_leg W _ _) = bead (N := N) t := by
  refine ext ?_ ?_
  · intro k l
    cases k with
    | zero => rfl
    | succ k =>
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ l)
      rfl
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine heq_of_eq (((bin (N := N) s t).singleton h (l := 1) (by change _ ≤ 2; decide)
    (picked (leg x .snd) (positive_leg W _ _) (0 : Fin 1))).trans ?_)
  exact N.unit t

theorem outside :
    (bin (N := N) s t).along h (leg x .out) (positive_leg W _ _) =
      bead (N := N) (Cells.times (N.atShape x) ⟨d,h⟩ rfl s t) := by
  refine ext ?_ ?_
  · intro k l
    cases k with
    | zero => rfl
    | succ k =>
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ l)
      rfl
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine heq_of_eq (((bin (N := N) s t).snoc h (l := 0) (u := 1) (by decide) (by change _ ≤ 2; decide)
    (picked (leg x .out) (positive_leg W _ _) (0 : Fin 1))).trans ?_)
  rw [singleton]
  change Cells.times (N.atShape x) ⟨d,h⟩ rfl
    ((N.pull _ (W.unit x)).val _ s) ((N.pull _ (W.unit x)).val _ t) =
    Cells.times (N.atShape x) ⟨d,h⟩ rfl s t
  rw [N.unit, N.unit]

end String
end Native
end
end WeakUnits.Cells
