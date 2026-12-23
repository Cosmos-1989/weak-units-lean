module
public import WeakUnits.PureRootDescent

@[expose] public section

/-! # Two-column diagrams, lower products and change of the inner shape -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

namespace String
variable {J : Cat} {W : Wide J} {x y : J.Obj} {N : System A.next W}
    {u v w z : A.X a} {h : d < 4}

theorem as_bin (r : String N a (rep x 2)) :
    ∃ u v w : A.X a, ∃ s : Cells.Hom (N.atShape x) u v, ∃ t : Cells.Hom (N.atShape x) v w,
      bin (N := N) s t = r := by
  refine ⟨r.node 0 (Nat.zero_le _),r.node 1 (Nat.le_succ _),r.node 2 (Nat.le_refl _),
    r.cell (0 : Fin 2),r.cell (1 : Fin 2),?_⟩
  apply ext
  · intro k b
    change k ≤ 2 at b
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl <;> rfl
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) j <;> rfl

theorem bin_mul (p : S.P i a b c) {u' v' w' : A.X b}
    (s : Cells.Hom (N.atShape x) u v) (t : Cells.Hom (N.atShape x) v w)
    (s' : Cells.Hom (N.atShape x) u' v') (t' : Cells.Hom (N.atShape x) v' w') :
    mul p (bin (N := N) s t) (bin (N := N) s' t') =
      bin (N := N) ((N.atShape x).op (low p _ _ _ _) s s')
        ((N.atShape x).op (low p _ _ _ _) t t') := by
  apply ext
  · intro k l
    change k ≤ 2 at l
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl <;> rfl
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) j <;> rfl

theorem expanded (g : J.hom y x) (p : W.has g) (k : Nat) :
    W.step.has (expandMap g k) := ⟨fun _ _ _ _ q => q,fun _ _ _ => p⟩

theorem bin_along (s : Cells.Hom (N.atShape x) u v) (t : Cells.Hom (N.atShape x) v w)
    (h : d < 4) (g : J.hom y x) (p : W.has g) :
    (bin (N := N) s t).along h _ (expanded g p 2) =
      bin (N := N) ((N.pull _ p).val _ s) ((N.pull _ p).val _ t) := by
  refine ext (fun _ _ => rfl) ?_
  intro j
  have aux (j : Fin 2) := (bin (N := N) s t).singleton h (l := j.val) j.isLt
    (picked _ (expanded g p 2) j)
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) j
  · exact heq_of_eq (aux 0)
  · exact heq_of_eq (aux 1)

end String

end Native
end
end WeakUnits.Cells
