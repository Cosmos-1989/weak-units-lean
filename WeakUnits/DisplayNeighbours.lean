module
public import WeakUnits.DisplayAtBranch

@[expose] public section

/-! # Extracting at the marked letter in the presence of a horizontal sibling -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Ribbon
open PathCode Paths Paths.Shield Triple
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {x y z a b c u v w : Tile G} {R : Amount G}
    {i j k m n : Nat} {l r t : Flank G} {A B C F P Q T L J : Triple (Adjoin G)}
    {d e g f h : Tile (Adjoin G)}

namespace Pivot
variable (s : Pivot G) {X Y Z W : Triple G}

open Adjoin

structure Prepend (a : Tile G) (p q : Display G) : Prop where
  frame : AddLeft (inlet s.padding a) p.frame q.frame
  rest : H (later s.padding a) p.rest q.rest

structure Append (p : Display G) (a : Tile G) (q : Display G) : Prop where
  frame : AddRight p.frame (inlet s.padding a) q.frame
  rest : H p.rest (later s.padding a) q.rest

variable {s : Pivot G} {p q r t u₁ u₂ w₁ w₂ p₁ p₂ q₁ q₂ r₁ r₂ : Display G}

theorem prepend (h : H a b c) (u : Subword c s.word) (w : s.Good b p) :
    ∃ q, s.Good c q ∧ s.Prepend a p q := by
  have r := peeled _ (s.left_plain h u w.active)
  obtain ⟨e,f,v,t,g⟩ := square r w.cut (s.subst.products h)
  have k : s.depthAt c = s.depthAt b := height_right h s.protectedPair.simple u w.active
  obtain ⟨B,a',_⟩ := w.assembled.prepend v
  let C : Triple (Adjoin G) := ⟨B.left,p.frame.mid,p.frame.right⟩
  have j : AddLeft (inlet s.padding a) p.frame C := ⟨a'.side,rfl,rfl⟩
  refine ⟨⟨C,e,f⟩,⟨?_,?_,g⟩,j,t⟩
  · change s.route c C
    unfold route
    rw [j.side.in_size,j.mid,← r.vertical.1]
    exact AtInputs.right h (s.simple u) w.active w.route
  rw [k]
  exact (s.frame_left _ j).total w.assembled v

theorem append (h : H a b c) (u : Subword c s.word) (w : s.Good a p) :
    ∃ q, s.Good c q ∧ s.Append p b q := by
  have r := peeled _ (s.right_plain h u w.active)
  obtain ⟨e,f,v,t,g⟩ := square w.cut r (s.subst.products h)
  have k : s.depthAt c = s.depthAt a := height_left h s.protectedPair.simple u w.active
  obtain ⟨B,a',_⟩ := w.assembled.append v
  let C : Triple (Adjoin G) := ⟨p.frame.left,p.frame.mid,B.right⟩
  have j : AddRight p.frame (inlet s.padding b) C := ⟨rfl,rfl,a'.side⟩
  refine ⟨⟨C,e,f⟩,⟨AtInputs.left h (s.simple u) w.active w.route,?_,g⟩,j,t⟩
  rw [k]
  exact (s.frame_right _ j).total w.assembled v

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
