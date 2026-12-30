module
public import WeakUnits.StrictProductNerve

@[expose] public section

/-! # Binary shapes and their three maps from the globe -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {n k i : Nat} {K L : SetPre (theta n)}

def forkShape : ∀ (n _k _i : Nat), (theta n).Obj
  | 0, _, _ => ()
  | n+1, 0, _ => (theta (n+1)).pt
  | n+1, k+1, 0 => rep (C := theta n) (disk n k) 2
  | n+1, k+1, i+1 => susp (C := theta n) (forkShape n k i)

def forkLeg : ∀ (n k i : Nat), Side → (theta n).hom (disk n k) (forkShape n k i)
  | 0, _, _, _ => ()
  | n+1, 0, _, _ => (theta (n+1)).unit _
  | n+1, k+1, 0, s => leg (disk n k) s
  | n+1, k+1, i+1, s => up (forkLeg n k i s)

theorem joins_iff (s : k ≤ n) (h : i < k) {a b c : K.obj (disk n k)} :
    Joins n k i K a b c ↔
      ∃ t : K.obj (forkShape n k i), K.res (forkLeg n k i .fst) t = a ∧
        K.res (forkLeg n k i .snd) t = b ∧ K.res (forkLeg n k i .out) t = c := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero => exact Iff.rfl
      | succ i =>
        exact ih (K := homs (C := theta n) K) (Nat.le_of_succ_le_succ s)
          (Nat.lt_of_succ_lt_succ h)

theorem joins_lower {K : SetPre (theta 4)} (h : i < 3) {a b c : K.obj (disk 4 3)} :
    Joins 3 3 i (K.pull (Reduction.top 3).i) a b c ↔ Joins 4 3 i K a b c := by
  erw [joins_iff (Nat.le_refl 3) h,joins_iff (by decide : 3 ≤ 4) h]
  have w : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases w with rfl|rfl|rfl
  · have m (e : Side) : (Reduction.top 3).i.map (forkLeg 3 3 0 e) = forkLeg 4 3 0 e := by
      cases e <;> refine Hom.ext rfl (fun _ _ _ k => ?_)
      · obtain rfl := edge_unique (0 : Fin 2) k
        exact (Reduction.top 2).i.ident (disk 2 2)
      · obtain rfl := edge_unique (1 : Fin 2) k
        exact (Reduction.top 2).i.ident (disk 2 2)
      exact (Reduction.top 2).i.ident (disk 2 2)
    change (∃ t : K.obj (forkShape 4 3 0),
      K.res ((Reduction.top 3).i.map (forkLeg 3 3 0 .fst)) t = a ∧
      K.res ((Reduction.top 3).i.map (forkLeg 3 3 0 .snd)) t = b ∧
      K.res ((Reduction.top 3).i.map (forkLeg 3 3 0 .out)) t = c) ↔ _
    erw [m,m,m]
    exact Iff.rfl
  · have m (e : Side) : (Reduction.top 3).i.map (forkLeg 3 3 1 e) = forkLeg 4 3 1 e := by
      cases e <;> refine Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ k => ?_))
      · obtain rfl := edge_unique (0 : Fin 2) k
        exact (Reduction.top 1).i.ident (disk 1 1)
      · obtain rfl := edge_unique (1 : Fin 2) k
        exact (Reduction.top 1).i.ident (disk 1 1)
      exact (Reduction.top 1).i.ident (disk 1 1)
    change (∃ t : K.obj (forkShape 4 3 1),
      K.res ((Reduction.top 3).i.map (forkLeg 3 3 1 .fst)) t = a ∧
      K.res ((Reduction.top 3).i.map (forkLeg 3 3 1 .snd)) t = b ∧
      K.res ((Reduction.top 3).i.map (forkLeg 3 3 1 .out)) t = c) ↔ _
    erw [m,m,m]
    exact Iff.rfl
  · have m (e : Side) : (Reduction.top 3).i.map (forkLeg 3 3 2 e) = forkLeg 4 3 2 e := by
      cases e <;> refine Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ k => ?_)))
      · obtain rfl := edge_unique (0 : Fin 2) k
        exact (Reduction.top 0).i.ident (disk 0 0)
      · obtain rfl := edge_unique (1 : Fin 2) k
        exact (Reduction.top 0).i.ident (disk 0 0)
      exact (Reduction.top 0).i.ident (disk 0 0)
    change (∃ t : K.obj (forkShape 4 3 2),
      K.res ((Reduction.top 3).i.map (forkLeg 3 3 2 .fst)) t = a ∧
      K.res ((Reduction.top 3).i.map (forkLeg 3 3 2 .snd)) t = b ∧
      K.res ((Reduction.top 3).i.map (forkLeg 3 3 2 .out)) t = c) ↔ _
    erw [m,m,m]
    exact Iff.rfl

end
end WeakUnits.StrictTower.Globes
