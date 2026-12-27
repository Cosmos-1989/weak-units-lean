module
public import WeakUnits.NativeBead

@[expose] public section

/-! # Recovering the boundary and label of a single column -/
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

def readBead (N : System A.next W) (x : J.Obj) (v : String N a (susp x)) :
    Σ b, (N.atShape x).X b := ⟨bd (v.node 0 (Nat.zero_le _)) (v.node 1 (Nat.le_refl _)),v.cell (0 : Fin 1)⟩

def peel (N : System A.next W) (x : J.Obj) (v : Σ a, String N a (susp x)) :
    Σ b, (N.atShape x).X b := readBead N x v.2

theorem decode {e : A.Ends} (v : (N.atShape x).X e) :
    readBead N x (bead v) = ⟨e,v⟩ := rfl

theorem as_bead (v : String N a (susp x)) :
    ∃ r s : A.X a, ∃ t : (N.atShape x).X (bd r s), bead (N := N) t = v := by
  refine ⟨v.node 0 (Nat.zero_le _),v.node 1 (Nat.le_refl _),v.cell (0 : Fin 1),?_⟩
  apply ext
  · intro k b
    cases k with
    | zero => rfl
    | succ k =>
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ b)
      rfl
  · intro j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

theorem bead_mul (p : S.P i a b c) {r s : A.X a} {t u : A.X b}
    (v : (N.atShape x).X (bd r s)) (w : (N.atShape x).X (bd t u)) :
    mul p (bead (N := N) v) (bead (N := N) w) =
      bead (N := N) ((N.atShape x).op (low p r s t u) v w) := by
  apply ext
  · intro k l
    cases k <;> rfl
  · intro j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

end String
end Native
end
end WeakUnits.Cells
