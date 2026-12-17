module
public import WeakUnits.ThreeNerve
public import WeakUnits.SkeletonPositive

@[expose] public section

/-! # Horizontal composition commutes with contraction of top strings -/
namespace WeakUnits.Rewriting.Strict3
open Theta Interval Interval.Stack
variable {E : Type} {M : Strict3 E} {X Y : Stack.Board}

abbrev Inside (M : Strict3 E) (X : Stack.Board) := Label (M.grouped .vertical) X
namespace Inside
variable (M)

noncomputable def nil (X : Stack.Board) : M.Inside X := M.monoidal.nil X
noncomputable def mul (p q : M.Inside X) : M.Inside X := M.monoidal.tensor p q
variable {M}

theorem base_nil (M : Strict3 E) (X : Stack.Board) :
    (nil M X).base = M.high.stack.unit () X.len := by
  apply Chain.eq_edge
  · intro i
    rw [Label.base_edge]
    rfl
  rw [Chain.total_src,Label.base_vertex]
  exact (M.high.src_id _).symm

theorem base_mul (p q : M.Inside X) :
    (mul M p q).base = M.high.stack.mul p.base q.base := by
  have t : Stack.fits M.high.row p.base q.base := rfl
  apply Chain.eq_edge
  · intro i
    rw [Label.base_edge]
    refine Eq.trans (M.bySide_total (p.string i) (q.string i)) ?_
    rw [← p.base_edge,← q.base_edge]
    exact (M.high.stack.part t _ _ _ _).symm
  rw [Chain.total_src,Label.base_vertex]
  refine Eq.trans ?_ ((congrArg M.high.src (M.high.stack.total t)).trans
    (M.high.src_tensor _ _)).symm
  exact congr (congrArg (@List.append E) ((p.base_vertex 0 _).symm.trans p.base.total_src.symm))
    ((q.base_vertex 0 _).symm.trans q.base.total_src.symm)

theorem reflects_unit (D : Directed M.direct) {p : M.Inside X}
    (h : ∀ i, (p.string i).Positive)
    (e : p.base = M.high.stack.unit () X.len) : p = nil M X := by
  refine Enriched.Panel.ext ?_ ?_
  · intro i hi
    exact (p.base_vertex i hi).symm.trans ((congrArg (fun a => Chain.vertex a i hi) e).trans
      (M.high.src_id []))
  intro i
  have u : (p.string i).total = M.high.id [] :=
    (p.base_edge i).symm.trans (congrArg (fun a => Chain.edge a i) e)
  have k : M.direct.Idle (p.string i).total := by
    rw [u,← M.e.unit]
    exact M.direct.idle_unit _
  have g := D _ (h i) k
  change p.string i = (nil M X).string i
  apply Chain.ext
  intro j l a b
  have endpt : l = Shape.len (X.slot i) := by omega
  exact ((p.string i).congr (show j = 0 by omega) endpt
    (c := Nat.zero_le _) (d := Nat.le_refl _)).trans u

end Inside
end WeakUnits.Rewriting.Strict3
