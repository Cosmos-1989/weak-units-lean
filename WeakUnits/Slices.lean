module
public import WeakUnits.RigidIntervals

@[expose] public section

/-! # Cross sections of a labelled rectangular array

One top interval in every column gives an ordinary chain in the lower
direction. The interval may be empty in some or all columns.
-/
namespace WeakUnits.Interval.Stack.Label
open Theta Pasting
variable {C : Type} {A B : Category C} {T : Stack A B} {X Y : Board}
   {x : (theta 1).Obj}
variable (p : Label T X) (f : Enriched.Pick (S := theta 1) x X)

noncomputable def slice (k l : Nat) (a : k ≤ l) (b : l ≤ Shape.len x) : Chain B X.len where
  part i j u v := (p.path f i j u v).part k l a b
  idle i hi := by
    rw [path_point]
    exact B.idle_unit _
  join i j t u v w := by
    have h := p.path_fit f i j t u v w
    rw [p.path_mul f i j t u v w]
    exact ⟨T.pair h k l a b,(T.part h k l a b).symm⟩

theorem slice_part (k l a b i j u v) :
    (p.slice f k l a b).part i j u v = (p.path f i j u v).part k l a b := rfl

theorem slice_edge (k l a b) (i : Fin X.len) :
    (p.slice f k l a b).edge i =
      ((p.string i).res (Hom.outer (f i))).part k l a b := by
  unfold Chain.edge
  rw [slice_part,path_edge p f i]

theorem slice_vertex (k l a b i hi) :
    (p.slice f k l a b).vertex i hi = p.obj i hi := by
  unfold Chain.vertex
  rw [slice_part,path_point]
  exact B.src_unit _

theorem slice_outer (q : Label T Y) (d : Hom X Y) (i : Fin X.len)
    (k l a b) :
    ((q.pull d).string i).part k l a b =
      ((q.slice (T.enriched.pick d i) k l a b).res d.outer).edge i := rfl

theorem first_slice (G : Grid A B) (l b) (i : Fin X.len)
    (u : Support.Ordinal.Active (Hom.outer (f i))) :
    G.width.rank ((p.slice f 0 l (Nat.zero_le _) b).edge i) =
      G.width.rank (p.base.edge i) := by
  rw [slice_edge,Length.first u,base_edge]
  exact G.upstream ((p.string i).cut _ _)

end WeakUnits.Interval.Stack.Label
