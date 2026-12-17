module
public import WeakUnits.TwoPositions

@[expose] public section

/-! # Evaluation on a two-dimensional base -/
namespace WeakUnits.Interval.Stack.Label
open Theta Pasting
variable {C : Type} {A B : Category C} {T : Stack A B} {X Y : Board}

def tile (p : Label T X) (i : Place X) := (p.string i.1).edge i.2

noncomputable def combine (p : Label T X) (w : Place X → C) :=
  p.base.all (fun j => (p.string j).all (fun l => w ⟨j,l⟩))

noncomputable def line (p : Label T Y) (f : Hom X Y) (i : Place X) : Chain B Y.len :=
  p.slice (T.enriched.pick f i.1) i.2.val (i.2.val+1) (Nat.le_succ _) i.2.isLt

noncomputable def across (p : Label T Y) (f : Hom X Y) (i : Place X)
    (w : Place Y → C) (j : Fin Y.len) :=
  (p.string j).portion (Hom.outer (T.enriched.pick f i.1 j)) i.2 (fun l => w ⟨j,l⟩)

noncomputable def portion (p : Label T Y) (f : Hom X Y) (i : Place X) (w : Place Y → C) :=
  (p.line f i).portion f.outer i.1 (p.across f i w)

theorem line_edge (p : Label T Y) (f : Hom X Y) (i : Place X) (j : Fin Y.len) :
    (p.line f i).edge j = ((p.string j).res (Hom.outer (T.enriched.pick f i.1 j))).edge i.2 :=
  p.slice_edge _ _ _ _ _ _

theorem line_vertex (p : Label T Y) (f : Hom X Y) (i : Place X) (k h) :
    (p.line f i).vertex k h = p.obj k h := p.slice_vertex _ _ _ _ _ _ _

theorem line_outer (p : Label T Y) (f : Hom X Y) (i : Place X) :
    ((p.line f i).res f.outer).edge i.1 = (p.pull f).tile i := rfl

def Same (p q : Label T X) :=
  (∀ i hi, p.obj i hi = q.obj i hi) ∧
  ∀ j k hk, (p.string j).vertex k hk = (q.string j).vertex k hk

variable {p q : Label T Y}
namespace Same

theorem combine_eq (h : p.Same q) : p.combine q.tile = q.base.total := by
  have u : (fun j => (p.string j).all (fun l => q.tile ⟨j,l⟩)) = q.base.edge := by
    funext j
    exact ((p.string j).all_eq (q.string j) (h.2 j)).trans (q.base_edge j).symm
  unfold combine
  rw [u]
  exact p.base.all_eq _ (fun i hi => (p.base_vertex _ _).trans
    ((h.1 i hi).trans (q.base_vertex _ _).symm))

theorem portion_eq (h : p.Same q) (f : Hom X Y) (i : Place X) :
    p.portion f i q.tile = (q.pull f).tile i := by
  rw [← q.line_outer f i]
  apply Chain.portion_eq
  · exact fun k hk => (p.line_vertex _ _ _ _).trans
      ((h.1 k hk).trans (q.line_vertex _ _ _ _).symm)
  intro j _
  rw [line_edge]
  exact (p.string j).portion_eq (h.2 j) (fun _ _ => rfl)



end Same
end WeakUnits.Interval.Stack.Label
