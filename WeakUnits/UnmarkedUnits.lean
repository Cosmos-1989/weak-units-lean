module
public import WeakUnits.ColouredInterchange

@[expose] public section

/-! # Identities contribute no events to a substituted diagram -/

namespace WeakUnits.Rewriting.Marked.Colour
open Cube Axis

variable {P : Rules} {Z : Three P} {I J K L : Type} {a b c u : Cell3 Z} {d : Axis}
    {p : Script Z I} {q : Script Z J} {r : Script Z K} {s : Script Z L}

/-- An identity has a presentation on the empty set. -/
theorem idle (Z : Three P) (x : Cell P) :
    Realizes ([] : Script Z Empty) (Cell3.id x) :=
  ⟨⟨List.nodup_nil,fun i => nomatch i⟩,Path3.id x,rfl,rfl⟩

theorem no_name (h : Realizes p a) (e : a.count = 0) : ∀ _ : I, False := by
  obtain ⟨u,rfl,v⟩ := h.rep
  have w : (plain p).length = 0 := v ▸ (show u.steps.length = 0 from e)
  intro i
  have m := h.enum.2 i
  have z : p = [] := List.eq_nil_of_length_eq_zero (by simpa only [plain,List.length_map] using w)
  rw [z] at m
  exact List.not_mem_nil m

def dropLeft : Empty ⊕ I → I := Sum.elim Empty.elim id
def dropRight : I ⊕ Empty → I := Sum.elim id Empty.elim

theorem remove_left (h : Realizes p a) (d : Axis) :
    Identifies (d.packed a.src (d.leftUnit a.src) ([] : Script Z Empty) p) p dropLeft := by
  apply equal_colours ((idle Z _).product h (d.left_fit a.src)) h
  rw [product (idle Z _) h (d.left_fit a.src)]
  exact d.left (eval h id)

theorem remove_right (h : Realizes p a) (d : Axis) :
    Identifies (d.packed (d.rightUnit a.src) a.dst p ([] : Script Z Empty)) p dropRight := by
  apply equal_colours (h.product (idle Z _) (d.right_fit a.src)) h
  rw [product h (idle Z _) (d.right_fit a.src)]
  exact d.right (eval h id)

theorem idle_merge {x y : Cell P} (_e : d.Fits x y) (Z : Three P) :
    Identifies (d.packed y x ([] : Script Z Empty) ([] : Script Z Empty))
      ([] : Script Z Empty) dropLeft :=
  .refl []

end WeakUnits.Rewriting.Marked.Colour
