module
public import WeakUnits.ShiftedSystems
public import WeakUnits.NativeBeadReading

@[expose] public section

/-! # Changing directions in a string fixes its vertices and acts column by column -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
variable {B C : Type} {n d e w v : Nat} {S : Signature B d w} {T : Signature C e v}
    {f : Shift S T} {J : Theta.Cat} {W : Wide J} {a b c : B} {x y : J.Obj}
namespace Compare
variable {L : Layer T} {N : System (f.layer L).next W} {M : System L.next W}
    (q : Compare (f.next L) N M) {X Y : Shape J} {h : d < w} {j : e < v}
/-- Use the canonical empty family so that substitution is strict on points. -/
def columns : (k : Nat) → (F : Fin k → Type) → (∀ i, F i) → ∀ i, F i
  | 0, _, _ => fun j => Fin.elim0 j
  | _+1, _, r => r

theorem apply_columns {k : Nat} {F : Fin k → Type} (r : ∀ i, F i) (j : Fin k) :
    columns k F r j = r j := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ => rfl

def push (r : String N a X) : String M (f.wall a) X where
  node := r.node
  cell := columns X.len _ (fun i => q.to _ _ (r.cell i))

def pull (r : String M (f.wall a) X) : String N a X where
  node := r.node
  cell i := q.inv _ _ (r.cell i)

theorem at_column (r : String N a X) (i : Fin X.len) :
    (q.push r).cell i = q.to _ _ (r.cell i) := apply_columns _ i

theorem left_string (r : String N a X) : q.pull (q.push r) = r := by
  refine String.ext (fun _ _ => rfl) ?_
  intro i
  exact heq_of_eq ((congrArg (q.inv _ _) (q.at_column r i)).trans (q.left _ _ _))

theorem right_string (r : String M (f.wall a) X) : q.push (q.pull r) = r := by
  refine String.ext (fun _ _ => rfl) ?_
  intro i
  exact heq_of_eq ((q.at_column (q.pull r) i).trans (q.right _ _ _))

theorem point (u : (f.layer L).X a) :
    q.push (String.point N u) = String.point M (a := f.wall a) u := rfl

theorem bead {b : (f.layer L).Ends} (u : (N.atShape x).X b) :
    q.push (String.bead (N := N) u) = String.bead (N := M) (q.to x b u) := by
  refine String.ext ?_ ?_
  · intro k hk
    cases k <;> rfl
  · intro i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

end Compare
end
end WeakUnits.Cells.Native.Shift
