module
public import WeakUnits.PanelTriangles

@[expose] public section

/-! # Preserving the selected two-cells under possibly noninjective relabelling -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval NerveStep
variable {P P' P'' : Rules} {Z : Three P} {Z' : Three P'} {Z'' : Three P''}
    {C : Computad Z} {D : Computad Z'} {E : Computad Z''}
noncomputable section

open Enriched Boundary Theta.Strings Theta.Collapse.Wreath

namespace Map₂
variable (m : Map₂ C D)

theorem selected_image {a : Cell P} (h : a.Selected) :
    ∀ p : C.Globe₂, p.principal.val = a → (m.grid p).principal.val.Selected := by
  induction h with
  | box i =>
    intro p h
    have v : C.letter₂ i = p := C.globe₂_eq
      (by rw [C.letter₂_val]; exact Nat.one_ne_zero) ((C.letter₂_val _).trans h.symm)
    rw [← v,m.letter,D.letter₂_val]
    exact .box _
  | @tensor a b _ _ ih jh =>
    intro p h
    have w : C.graph.Walk p.src (a.src ++ b.src) p.dst := by
      rw [← Cell.src_tensor,← h]
      exact p.principal.property
    obtain ⟨z,u,v⟩ := w.split
    let x : C.Two p.src z := ⟨a,u⟩
    let y : C.Two z p.dst := ⟨b,v⟩
    obtain ⟨r,e,_⟩ := classify₂_spec x
    obtain ⟨s,f,_⟩ := classify₂_spec y
    have k := (classify₂_spec x).2.2.trans f.symm
    have g : C.across (classify₂ x) (classify₂ y) = p := by
      refine Based.same (Stack.Label.globe_ext ?_) 0 (Nat.zero_le _)
        ((C.across_start k).trans e)
      exact (C.across_value k).trans ((both Cell.tensor r s).trans h.symm)
    have n := (m.target _).trans ((congrArg _ k).trans (m.source _).symm)
    rw [← g,m.across k,D.across_value n]
    exact .tensor (ih _ r) (jh _ s)
  | @seq a b e _ _ ih jh =>
    intro p h
    have w : C.graph.Walk p.src a.src p.dst := by
      rw [← Cell.src_seq e,← h]
      exact p.principal.property
    let x : C.Two p.src p.dst := ⟨a,w⟩
    let y : C.Two p.src p.dst := ⟨b,e ▸ (a.walk C.low p.src p.dst).mp w⟩
    obtain ⟨r,i,_⟩ := classify₂_spec x
    obtain ⟨s,j,_⟩ := classify₂_spec y
    have k := (congrArg Cell.dst r).trans (e.trans (congrArg Cell.src s).symm)
    have l := i.trans j.symm
    have g : C.along (classify₂ x) (classify₂ y) k = p := by
      refine Based.same (Stack.Label.globe_ext ?_) 0 (Nat.zero_le _) i
      exact (C.along_value k).trans ((both Cell.seq r s).trans h.symm)
    rw [← g,m.along k l,D.along_value]
    exact .seq (m.meeting k l) (ih _ r) (jh _ s)

theorem selected {p : C.Globe₂} (h : p.principal.val.Selected) :
    (m.grid p).principal.val.Selected :=
  m.selected_image h p rfl
end Map₂
end
end WeakUnits.Rewriting.Computad
