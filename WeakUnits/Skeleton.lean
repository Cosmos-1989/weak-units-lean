module
public import WeakUnits.Stack
public import WeakUnits.PositivePanels

@[expose] public section

/-! # Forgetting the subdivision of each top string -/
namespace WeakUnits.Interval.Stack
open Theta Pasting Collapse
abbrev Board := Shape (theta 1)
variable {C : Type} {A B : Category C} (T : Stack A B)
  {X Y : Board} {n : Nat}

abbrev Label (T : Stack A B) (X : Board) := T.enriched.Panel X

namespace Label
variable {T}

def string (p : Label T X) (j : Fin X.len) : Chain A (Shape.len (X.slot j)) := p.col j

def spokes (p : Label T X) : Chain.Spokes B X.len where
  obj := p.obj
  arr i := (p.string i).total
  src := p.src
  dst := p.dst

noncomputable def base (p : Label T X) : Chain B X.len := p.spokes.build

theorem base_edge (p : Label T X) (i) : p.base.edge i = (p.string i).total :=
  p.spokes.build_edge _

theorem base_vertex (p : Label T X) (i h) : p.base.vertex i h = p.obj i h :=
  p.spokes.build_vertex _ _

theorem base_src (p : Label T X) (i) : B.src (p.string i).total = p.obj _ (Nat.le_of_lt i.isLt) :=
  p.src i

theorem base_dst (p : Label T X) (i) : B.dst (p.string i).total = p.obj _ i.isLt :=
  p.dst i

noncomputable def path (p : Label T X) {x} (f : Enriched.Pick x X)
    (i j : Nat) (a : i ≤ j) (b : j ≤ X.len) : Chain A (Shape.len (C := Theta.base) x) :=
  (p.along f).part i j a b

theorem path_fit (p : Label T X) {x} (f : Enriched.Pick x X) (i j k a b c) :
    fits B (p.path f i j a (Nat.le_trans b c)) (p.path f j k b c) :=
  ((p.along f).join i j k a b c).1

theorem path_mul (p : Label T X) {x} (f : Enriched.Pick x X) (i j k a b c) :
    p.path f i k (Nat.le_trans a b) c =
      T.mul (p.path f i j a (Nat.le_trans b c)) (p.path f j k b c) :=
  ((p.along f).join i j k a b c).2.symm

theorem path_point (p : Label T X) {x} (f : Enriched.Pick x X) (i hi) :
    p.path f i i (Nat.le_refl _) hi = T.unit (p.obj i hi) _ :=
  ((p.along f).vertices i hi).trans (congrArg (T.enriched.unit (x := x)) (p.vertex f i hi))

theorem path_edge (p : Label T X) {x} (f : Enriched.Pick x X) (j : Fin X.len) :
    p.path f j.val (j.val+1) (Nat.le_succ _) j.isLt = (p.string j).res (Hom.outer (f j)) :=
  p.edge f j

theorem path_total (p : Label T X) {x} (f : Enriched.Pick x X) (i j a b)
    (h : ∀ t : Fin X.len, i ≤ t.val → t.val < j →
      Support.Ordinal.Active (Hom.outer (f t))) :
    (p.path f i j a b).total = p.base.part i j a b := by
  induction a with
  | refl =>
    rw [path_point,Chain.vertices,base_vertex]
    rfl
  | @step j a ih =>
    have r := p.path_fit f i j (j+1) a (Nat.le_succ j) b
    rw [path_mul p f i j (j+1) a (Nat.le_succ _) b,T.total r,
      ih (Nat.le_of_lt b) (fun t u v => h t u (Nat.lt_succ_of_lt v)),
      path_edge p f ⟨j,b⟩,Chain.res_active _ (h ⟨j,b⟩ a (Nat.lt_succ_self _)),← base_edge]
    exact (p.base.join _ _ _ _ _ _).2

noncomputable def pull (f : Hom X Y) (p : Label T Y) : Label T X := p.res f

theorem res_string (p : Label T Y) (f : Hom X Y) (i : Fin X.len) :
    (p.pull f).string i =
      p.path (T.enriched.pick f i) _ _ (f.outer.mono i.val _ (Nat.le_of_lt i.isLt) i.isLt
        (Nat.le_succ _)) (f.outer.bound _ i.isLt) := rfl

theorem res_base (p : Label T Y) {f : Hom X Y} (h : (Support.thetaSystem 2).active f) :
    (p.pull f).base = p.base.res f.outer := by
  apply Chain.eq_edge
  · intro i
    rw [base_edge,res_string]
    apply path_total
    intro t u v
    rw [T.enriched.picked f (i := i) (j := t) ⟨u,v⟩]
    exact (h.2 i t ⟨u,v⟩).1
  rw [Chain.total_src,Chain.total_src,base_vertex]
  exact (p.base_vertex _ (f.outer.bound 0 (Nat.zero_le _))).symm

theorem principal (p : Label T Y) {f : Hom X Y} (h : (Support.thetaSystem 2).active f) :
    (p.pull f).base.total = p.base.total := by
  rw [res_base p h]
  exact p.base.res_active h.1

end Label
end WeakUnits.Interval.Stack
