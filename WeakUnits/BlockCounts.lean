module
public import WeakUnits.ColumnMeasure

@[expose] public section

/-! # Every visited column contributes to each corresponding count -/
namespace WeakUnits.Rewriting.Strict3
open Interval Theta Stack
variable {E : Type} {M : Strict3 E} {x : Stack.Board} {X Y : Roof}

namespace Sheet

theorem contributes (p : M.Sheet Y) {f : Hom X Y} {i j}
    (u : Cross f.outer i j) (r : M.Inside (X.slot i) → Nat)
    (a : ∀ s t, r (Inside.mul M s t) = r s + r t) :
    r ((p.side j).pull (f.inner i j u)) ≤ r ((p.pull f).side i) := by
  let v := M.outside.pick f i
  let R : M.outside.hom.obj (X.slot i) → Nat := r
  have g : ∀ {s t b}, (M.outside.cat (X.slot i)).Seq s t b → R b = R s + R t := by
    rintro s t _ ⟨_,rfl⟩
    exact a _ _
  have l := Chain.edge_le (p := p.along v) R g (a := f.outer.mono _ _
    (Nat.le_of_lt i.isLt) i.isLt (Nat.le_succ _)) (b := f.outer.bound _ i.isLt) j u.1 u.2
  erw [Enriched.Panel.edge,show v j = _ from M.outside.picked f u] at l
  exact l

end Sheet
namespace Inside

theorem total_mul (p q : M.Inside x) :
    (mul M p q).base.total = M.high.tensor p.base.total q.base.total :=
  (congrArg Chain.total (base_mul p q)).trans
    (M.high.stack.total (p := p.base) (q := q.base) rfl)

theorem edge_mul (p q : M.Inside x) (i) :
    (mul M p q).base.edge i = M.high.tensor (p.base.edge i) (q.base.edge i) :=
  (congrArg (fun v => Chain.edge v i) (base_mul p q)).trans
    (M.high.stack.part (p := p.base) (q := q.base) rfl _ _ _ _)

theorem string_mul (p q : M.Inside x) (i) :
    (mul M p q).string i = M.bySide (p.string i) (q.string i) := rfl

theorem entry_mul (p q : M.Inside x) (i j) :
    ((mul M p q).string i).edge j = M.high.tensor ((p.string i).edge j) ((q.string i).edge j) :=
  M.bySide_part _ _ _ _ _ _

end Inside
end WeakUnits.Rewriting.Strict3

namespace WeakUnits.Rewriting
open Interval Theta Stack Strict3
variable {P : Rules} {Z : Three P} {X Y : Roof} {p : (strict Z).Sheet Y} {f : Hom X Y}

theorem sheet_width (h : p.Positive) {i j} (u : Cross f.outer i j) :
    ¬ (strict Z).high.row.Idle ((p.pull f).side i).base.total := by
  have g := h.1 j
  erw [Label.base_edge] at g
  have t := inside_width (Z := Z) (p := p.side j) (f.inner i j u) g
  apply (spaceWidth Z).pos
  apply Nat.lt_of_lt_of_le ((spaceWidth Z).ne t)
  exact Sheet.contributes p u (fun q => (spaceWidth Z).rank q.base.total)
    (fun s t => (spaceWidth Z).add ⟨rfl,(Inside.total_mul s t).symm⟩)

theorem sheet_height (h : p.Positive) {i j} (u : Cross f.outer i j) {k l}
    (v : Cross (Hom.outer (f.inner i j u)) k l) :
    ¬ (strict Z).high.vertical.Idle (((p.pull f).side i).base.edge k) := by
  have a := Label.lower_live (columnMeasure Z) (columnPersists Z)
    (p := p.side j) (f := f.inner i j u) (h.2.1 j) v
  apply (spaceLength Z).pos
  apply Nat.lt_of_lt_of_le ((spaceLength Z).ne a)
  exact Sheet.contributes p u (fun q => (spaceLength Z).rank (q.base.edge k))
    (fun s t => (spaceGrid Z).across ⟨rfl,(Inside.edge_mul s t k).symm⟩)

theorem sheet_depth (h : p.Positive) {i j} (u : Cross f.outer i j) {k l}
    (v : Cross (Hom.outer (f.inner i j u)) k l) {m n}
    (w : Cross (Hom.outer (Hom.inner (f.inner i j u) k l v)) m n) :
    ¬ (strict Z).direct.Idle ((((p.pull f).side i).string k).edge m) := by
  have a := Label.upper_live (columnMeasure Z) (p := p.side j)
    (f := f.inner i j u) (h.2.2 j) v w
  apply (topLength Z).pos
  apply Nat.lt_of_lt_of_le ((topLength Z).ne a)
  refine Sheet.contributes p u (fun q => (topLength Z).rank ((q.string k).edge m)) ?_
  intro s t
  exact (congrArg Cell3.count (Inside.entry_mul s t k m)).trans
    (Axis.count_lower (d := .horizontal) (a := (s.string k).edge m)
      (b := (t.string k).edge m) trivial)

end WeakUnits.Rewriting
