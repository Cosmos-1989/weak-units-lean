module
public import WeakUnits.NativeStrings

@[expose] public section

/-! # Nonempty intervals of a positive diagram and concatenation at a cut -/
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

variable (r : String N a X) (h : d < directions)

theorem singleton (w : l+1 ≤ X.len) (e : Pick W X x l (l+1)) :
    r.read h l (l+1) (Nat.lt_succ_self _) w e =
      r.entry ⟨l,w⟩ (e _ (Nat.le_refl _) (Nat.lt_succ_self _)) := by
  rw [read,dite_eq_right (Nat.lt_irrefl l)]

theorem snoc (t : l < u) (w : u+1 ≤ X.len) (e : Pick W X x l (u+1)) :
    r.read h l (u+1) (Nat.lt_succ_of_lt t) w e =
      (N.atShape x).op (high h _ _ _)
        (r.read h l u t (Nat.le_of_lt w) (e.clip (Nat.le_refl _) (Nat.le_succ _)))
        (r.entry ⟨u,w⟩ (e _ (Nat.le_of_lt t) (Nat.lt_succ_self _))) := by
  rw [read,dite_eq_left t]

theorem split (p : l < m) (q : m < u) (w : u ≤ X.len) (e : Pick W X x l u) :
    (N.atShape x).op (high h _ _ _)
      (r.read h l m p (Nat.le_trans (Nat.le_of_lt q) w) (e.clip (Nat.le_refl _) (Nat.le_of_lt q)))
      (r.read h m u q w (e.clip (Nat.le_of_lt p) (Nat.le_refl _))) =
        r.read h l u (Nat.lt_trans p q) w e := by
  induction q with
  | refl => rw [singleton,snoc _ _ p]; rfl
  | @step j t ih =>
    rw [snoc _ _ t,snoc _ _ (Nat.lt_trans p t)]
    exact ((N.atShape x).laws.1 (high h _ _ _) (high h _ _ _) (high h _ _ _) (high h _ _ _)
      _ _ _).symm.trans (congrArg (fun v => (N.atShape x).op (high h _ _ _) v _)
        (ih (Nat.le_of_lt w) (e.clip (Nat.le_refl l) (Nat.le_succ j))))

end String
end Native
end
end WeakUnits.Cells
