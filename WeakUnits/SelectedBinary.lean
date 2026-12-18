module
public import WeakUnits.SelectedValues

@[expose] public section

/-! # A binary diagram of selected cells and all three of its positive restrictions -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {L : Layer A.next} (N : Mark M.inside L)
    {X : Pre (theta (n+1))} (p : Values (M.select G h) X)
    (w : ∀ {a} (t : L.X a), G.has (a := a) (x := (theta n).pt) (N.val t))
    {x y z : A.X a}

theorem positive_leg {C : Cat} (W : Wide C) (x : C.Obj) (s : Side) :
    W.step.has (leg x s) := by
  cases s with
  | fst => exact Boundary.column_mem _ _ _
  | snd => exact Boundary.column_mem _ _ _
  | out =>
    refine ⟨Increasing.of_hits ?_,fun _ _ _ => W.unit _⟩
    intro j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(0 : Fin 2),Nat.le_refl _,show 0 < 2 by decide⟩

theorem lab_src (t : Cells.Hom L x y) :
    (Outer.dom X).app (M.lab G h N p w t) = M.tip G h p x :=
  (p.natural (a := a) (Strings.source (theta n).pt) (vertex_mem (site n) _ _)
    (N.val t).val (M.suspend G h (p := x) (q := y) _ (w t))).symm.trans
      (p.congr (N.val t).property.1)

theorem lab_tgt (t : Cells.Hom L x y) :
    (Outer.cod X).app (M.lab G h N p w t) = M.tip G h p y :=
  (p.natural (a := a) (Strings.target (theta n).pt) (vertex_mem (site n) _ _)
    (N.val t).val (M.suspend G h (p := x) (q := y) _ (w t))).symm.trans
      (p.congr (N.val t).property.2)

def bin (s : Cells.Hom L x y) (t : Cells.Hom L y z) :
    M.Grid G a (rep (theta n).pt 2) where
  obj j _ := if j = 0 then x else if j = 1 then y else z
  col := Fin.cases ⟨N.val s,w s⟩ (Fin.cases ⟨N.val t,w t⟩ (fun j => Fin.elim0 j))

theorem bin_first (s : Cells.Hom L x y) (t : Cells.Hom L y z) :
    (F.nerve a).res (leg (theta n).pt .fst) ((M.bin G N w s t).label M G) = (N.val s).val :=
  (F.spine_at a).col ((M.bin G N w s t).strip M G) (0 : Fin 2)

theorem bin_second (s : Cells.Hom L x y) (t : Cells.Hom L y z) :
    (F.nerve a).res (leg (theta n).pt .snd) ((M.bin G N w s t).label M G) = (N.val t).val :=
  (F.spine_at a).col ((M.bin G N w s t).strip M G) (1 : Fin 2)

end Mark
end
end Family
end WeakUnits.Cells
