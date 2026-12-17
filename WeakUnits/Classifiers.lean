module
public import WeakUnits.GlobeLabel

@[expose] public section

/-! # Generating globe labels and their injectivity -/
namespace WeakUnits.Rewriting
open Theta Collapse Cube
variable {P : Rules} {Z : Three P}

theorem Exchange.short {p q : History P} (h : Exchange p q) (k : p.length ≤ 1) : p = q := by
  induction h with
  | refl => rfl
  | swap => simp only [List.length_append,List.length_cons] at k; omega
  | symm h ih => exact (ih (h.length.symm ▸ k)).symm
  | trans h _ ih jh => exact (ih k).trans (jh (h.length ▸ k))

theorem Cell.box_injective (P : Rules) : Function.Injective (Cell.box P) := by
  intro i j h
  have e : [Step.mk (P := P) [] i []] = [Step.mk (P := P) [] j []] :=
    (Cell.eq.mp h).2.short (Nat.le_refl _)
  exact congrArg Step.rule (List.cons.inj e).1

theorem Cell3.letter_injective (Z : Three P) :
    Function.Injective (fun z => Cell3.single (atom Z z)) := by
  intro i j h
  have e : raiseArrow (Z := Z) (Cell.box Z.enlarged (.inl i)) =
      raiseArrow (Z := Z) (Cell.box Z.enlarged (.inl j)) :=
    Subtype.ext ((raise_new Z i).trans (h.trans (raise_new Z j).symm))
  have k := congrArg flatten e
  rw [flatten_raise,flatten_raise] at k
  exact Sum.inl.inj (Cell.box_injective _ k)

namespace Computad
variable (C : Computad Z)

theorem legal₂ (b : P.Box) : ∃ i j, C.graph.Walk i (Cell.box P b).src j := by
  obtain ⟨i,j,u,_⟩ := C.low b
  exact ⟨i,j,by change C.graph.Walk _ (Path.box P b).src _; rw [Path.src_box]; exact u⟩

theorem legal₃ (z : Z.shape.Box) :
    ∃ i j, C.graph.Walk i (Cell3.single (atom Z z)).src.src j := by
  obtain ⟨i,j,u,_⟩ := C.high z
  refine ⟨i,j,?_⟩
  change C.graph.Walk _ ((atom Z z).atSide false).src _
  rw [atom_side]
  change C.graph.Walk _ ((Z.side false).insert z).src _
  rw [Fill.src]
  exact u

noncomputable def letter₂ (b : P.Box) : C.Globe₂ :=
  classify₂ (C := C) (i := (C.legal₂ b).choose) (j := (C.legal₂ b).choose_spec.choose)
    ⟨Cell.box P b,(C.legal₂ b).choose_spec.choose_spec⟩

noncomputable def letter₃ (z : Z.shape.Box) : C.Globe₃ :=
  classify₃ (C := C) (i := (C.legal₃ z).choose) (j := (C.legal₃ z).choose_spec.choose)
    ⟨Cell3.single (atom Z z),(C.legal₃ z).choose_spec.choose_spec⟩

theorem letter₂_val (b : P.Box) : (C.letter₂ b).principal.val = Cell.box P b := by
  unfold letter₂
  exact (classify₂_spec _).1

theorem letter₃_val (z : Z.shape.Box) :
    (C.letter₃ z).principal.val = Cell3.single (atom Z z) := by
  unfold letter₃
  exact (classify₃_spec _).1

theorem letter₂_inj : Function.Injective C.letter₂ := by
  intro i j h
  apply Cell.box_injective P
  rw [← C.letter₂_val,← C.letter₂_val,h]

theorem letter₃_inj : Function.Injective C.letter₃ := by
  intro i j h
  apply Cell3.letter_injective Z
  change Cell3.single (atom Z i) = Cell3.single (atom Z j)
  rw [← C.letter₃_val,← C.letter₃_val,h]

theorem outside₂ (b : P.Box) : ¬ C.grade₂.lower.has (x := (topGlobe 2).obj) (C.letter₂ b) := by
  change ¬ (C.letter₂ b).principal.val.count = 0
  rw [C.letter₂_val]
  exact Nat.one_ne_zero

theorem outside₃ (z : Z.shape.Box) : ¬ C.grade₃.lower.has (x := (topGlobe 3).obj) (C.letter₃ z) := by
  change ¬ (C.letter₃ z).principal.val.count = 0
  rw [C.letter₃_val]
  exact Nat.one_ne_zero

noncomputable def boxes := C.grade₂.generators C.located₂ C.letter₂ C.letter₂_inj C.outside₂
noncomputable def cubes := C.grade₃.generators C.located₃ C.letter₃ C.letter₃_inj C.outside₃

end Computad
end WeakUnits.Rewriting
