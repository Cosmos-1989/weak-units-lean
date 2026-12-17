module
public import WeakUnits.Roof

@[expose] public section

/-! # Contraction of a three-dimensional presentation is natural for active maps -/
namespace WeakUnits.Rewriting.Strict3
open Theta Interval Stack
variable {E : Type} {M : Strict3 E} {X Y : Roof}

abbrev Sheet (M : Strict3 E) (X : Roof) := M.outside.Panel X

namespace Sheet

def side (p : M.Sheet X) (i : Fin X.len) : M.Inside (X.slot i) := p.col i

noncomputable def down (p : M.Sheet X) : Label M.high.stack X.down where
  obj _ _ := ()
  col i := (p.side i).base
  src _ := rfl
  dst _ := rfl

noncomputable def pull (f : Hom X Y) (p : M.Sheet Y) : M.Sheet X := p.res f

noncomputable def block (p : M.Sheet X) {x : Stack.Board} (f : Enriched.Pick (S := theta 2) x X)
    (i j : Nat) (a : i ≤ j) (b : j ≤ X.len) : M.Inside x :=
  (p.along f).part i j a b

theorem block_point (p : M.Sheet X) {x : Stack.Board} (f : Enriched.Pick (S := theta 2) x X) (i hi) :
    p.block f i i (Nat.le_refl _) hi = Inside.nil M x :=
  ((p.along f).vertices i hi)

theorem block_edge (p : M.Sheet X) {x : Stack.Board} (f : Enriched.Pick (S := theta 2) x X) (j : Fin X.len) :
    p.block f j.val (j.val+1) (Nat.le_succ _) j.isLt =
      Label.pull (f j) (p.side j) := p.edge f j

theorem block_mul (p : M.Sheet X) {x : Stack.Board} (f : Enriched.Pick (S := theta 2) x X)
    (i j k a b c) : p.block f i k (Nat.le_trans a b) c =
    Inside.mul M (p.block f i j a (Nat.le_trans b c)) (p.block f j k b c) :=
  ((p.along f).join i j k a b c).2.symm

theorem pull_side (p : M.Sheet Y) (f : Hom X Y) (i) :
    (p.pull f).side i = p.block (M.outside.pick f i) _ _
      (f.outer.mono _ _ (Nat.le_of_lt i.isLt) i.isLt (Nat.le_succ _)) (f.outer.bound _ i.isLt) := rfl

theorem block_base (p : M.Sheet X) {x : Stack.Board} (f : Enriched.Pick (S := theta 2) x X)
    (g : Enriched.Pick (S := theta 1) (OrdinalShape.std x.len) X.down) (i j a b)
    (u : ∀ t : Fin X.len, i ≤ t.val → t.val < j → (Support.thetaSystem 2).active (f t))
    (v : ∀ t : Fin X.len, i ≤ t.val → t.val < j → Hom.outer (C := theta 1) (f t) = Hom.outer (C := Theta.base) (g t)) :
    (p.block (x := x) f i j a b).base = p.down.path (x := OrdinalShape.std x.len) g i j a b := by
  induction a with
  | refl =>
    rw [block_point,Inside.base_nil]
    exact (Label.path_point p.down g i b).symm
  | @step j a ih =>
    erw [block_mul p f i j (j+1) a (Nat.le_succ _) b,Inside.base_mul,
      ih (Nat.le_of_lt b) (fun t l k => u t l (Nat.lt_succ_of_lt k))
        (fun t l k => v t l (Nat.lt_succ_of_lt k)),
      block_edge p f ⟨j,b⟩,Label.res_base _ (u ⟨j,b⟩ a (Nat.lt_succ_self _)),
      Label.path_mul _ g i j (j+1) a (Nat.le_succ _) b,Label.path_edge _ g ⟨j,b⟩,
      v ⟨j,b⟩ a (Nat.lt_succ_self _)]
    rfl

theorem down_pull (p : M.Sheet Y) {f : Hom X Y} (h : (Support.thetaSystem 3).active f) :
    (p.pull f).down = p.down.pull (Roof.project f) := by
  refine Enriched.Panel.ext (fun _ _ => rfl) ?_
  intro i
  change Fin X.len at i
  change ((p.pull f).side i).base = (p.down.pull (Roof.project f)).string i
  erw [pull_side,Label.res_string]
  apply block_base
  · intro t u v
    rw [M.outside.picked f (i := i) (j := t) ⟨u,v⟩]
    exact h.2 i t _
  intro t u v
  rw [M.outside.picked f (i := i) (j := t) ⟨u,v⟩,
    M.high.stack.enriched.picked (Roof.project f) (i := i) (j := t) ⟨u,v⟩]
  rfl

noncomputable def principal (p : M.Sheet X) : M.high.hom := p.down.base.total

theorem principal_pull (p : M.Sheet Y) {f : Hom X Y} (h : (Support.thetaSystem 3).active f) :
    (p.pull f).principal = p.principal := by
  unfold principal
  rw [down_pull _ h]
  exact Label.principal _ (Roof.project_active h)

end Sheet
end WeakUnits.Rewriting.Strict3
