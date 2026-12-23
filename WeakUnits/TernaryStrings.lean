module
public import WeakUnits.PureCuts

@[expose] public section

/-! # The two binary coarsenings of a triple composite -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

namespace Profile

def merge (P : Profile n) (k : Nat) (l : 0 < k) (r : k < 3) :=
  cut (P := P) P.three k l r (allId P.shape 3)

theorem merge_pos (P : Profile n) (k : Nat) (l : 0 < k) (r : k < 3) :
    (site (n+1)).has (P.merge k l r) :=
  cut_pos (P := P) (R := P.three) k l r (allId P.shape 3) (fun _ => (site n).unit _)

theorem merge_active (P : Profile n) (k : Nat) (l : 0 < k) (r : k < 3) :
    (Support.thetaSystem (n+1)).active (P.merge k l r) :=
  cut_active (P := P) (R := P.three) k l r (allId P.shape 3)
    (fun _ => (Support.thetaSystem n).active_id _)

end Profile

namespace String
variable {P : Profile n} {N : System A.next (site n)} {u v w z : A.X a}
    (s : Cells.Hom (N.atShape P.shape) u v)
    (t : Cells.Hom (N.atShape P.shape) v w)
    (r : Cells.Hom (N.atShape P.shape) w z)

def tri : String N a (rep P.shape 3) where
  node k _ := if k = 0 then u else if k = 1 then v else if k = 2 then w else z
  cell := Fin.cases s (Fin.cases t (Fin.cases r (fun j => Fin.elim0 j)))

variable (h : d < 4)

theorem merge_left :
    (tri (N := N) (P := P) s t r).along h _ (P.merge_pos 2 (by decide) (by decide)) =
      bin (N := N) ((N.atShape P.shape).op (high h _ _ _) s t) r := by
  let T := tri (N := N) (P := P) s t r
  have g := P.merge_pos 2 (by decide) (by decide)
  apply ext
  · intro k l
    change k ≤ 2 at l
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl <;> rfl
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) j
  · refine heq_of_eq ((T.snoc h (l := 0) (u := 1) Nat.zero_lt_one (Nat.le_succ _)
      (picked _ g (0 : Fin 2))).trans ?_)
    rw [singleton]
    exact pairEq ((N.atShape P.shape).op (high h _ _ _)) (N.unit s) (N.unit t)
  · exact heq_of_eq ((T.singleton h (l := 2) (Nat.le_refl _) (picked _ g (1 : Fin 2))).trans
      (N.unit r))

theorem merge_right :
    (tri (N := N) (P := P) s t r).along h _ (P.merge_pos 1 (by decide) (by decide)) =
      bin (N := N) s ((N.atShape P.shape).op (high h _ _ _) t r) := by
  let T := tri (N := N) (P := P) s t r
  have g := P.merge_pos 1 (by decide) (by decide)
  apply ext
  · intro k l
    change k ≤ 2 at l
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl <;> rfl
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) j
  · exact heq_of_eq ((T.singleton h (l := 0) (Nat.le_of_lt (Nat.le_succ 2))
      (picked _ g (0 : Fin 2))).trans (N.unit s))
  · refine heq_of_eq ((T.snoc h (l := 1) (u := 2) (by decide) (Nat.le_refl _)
      (picked _ g (1 : Fin 2))).trans ?_)
    rw [singleton]
    exact pairEq ((N.atShape P.shape).op (high h _ _ _)) (N.unit t) (N.unit r)

end String

end Native
end
end WeakUnits.Cells
