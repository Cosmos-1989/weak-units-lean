module
public import WeakUnits.ShiftedProducts

@[expose] public section

/-! # Naturality for arbitrary positive operators, including nonadjacent restrictions -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
variable {B C : Type} {n d e w v : Nat} {S : Signature B d w} {T : Signature C e v}
    {f : Shift S T} {J : Theta.Cat} {W : Wide J} {a b c : B} {x y : J.Obj}
namespace Compare
variable {L : Layer T} {N : System (f.layer L).next W} {M : System L.next W}
    (q : Compare (f.next L) N M) {X Y : Shape J} {h : d < w} {j : e < v}
variable (h : d < w) (j : e < v)

theorem read {l u : Nat} (r : String N a X) (t : l < u) (g : u ≤ X.len)
    (k : String.Pick W X x l u) :
    q.to x _ (r.read h l u t g k) = (q.push r).read j l u t g k := by
  induction t with
  | refl =>
    rw [String.singleton,String.singleton]
    exact q.entry r ⟨l,g⟩ _
  | @step m z ih =>
    rw [String.snoc _ _ z,String.snoc _ _ z]
    refine (q.top h j _ _).trans ?_
    exact String.pairEq ((M.atShape x).op (high j _ _ _))
      (ih (Nat.le_of_lt g) (k.clip (Nat.le_refl l) (Nat.le_succ m)))
      (q.entry r ⟨m,g⟩ _)

def step : Compare f (extend h N) (extend j M) where
  to _ _ := q.push
  inv _ _ := q.pull
  left _ _ := q.left_string
  right _ _ := q.right_string
  natural := by
    intro X Y a g t r
    refine String.ext (fun _ _ => rfl) ?_
    intro k
    exact heq_of_eq ((q.at_column (String.along h g t r) k).trans
      (q.read h j r (t.1.step k) (Theta.Hom.outer g |>.bound _ k.isLt)
        (String.picked g t k)))
  mult p r s := q.lower p r s

end Compare
end
end WeakUnits.Cells.Native.Shift
