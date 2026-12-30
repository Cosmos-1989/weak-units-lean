module
public import WeakUnits.PathSpanProjections

@[expose] public section

/-! # Simultaneous replacement of a whole zigzag by two natural trivial fibrations -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site Pasting
open Ordinary (Change RelFun Relative Zigzag)
open Rect.Direct (category)
noncomputable section
universe i j
variable {C : Cat} {M : Pre C → Prop} (P : Theory M)
    {I : Ordinary.Relative.{i,j}} {A B E : Ordinary.RelFun I (category M)}
def Resolved (A B : RelFun I (category M)) :=
  ∃ (W : RelFun I (category M)) (p : Change W A) (q : Change W B), Fibres p ∧ Fibres q

include P in
theorem zigzag_trivial : Zigzag A B ↔ Resolved A B := by
  constructor
  · intro h
    obtain ⟨W,⟨p⟩,⟨q⟩⟩ := (zigzag P).mp h
    let u := projectLeft P p (identity P A)
    let v := projectLeft P q (identity P B)
    exact ⟨joined P u v,
      follow P (projectLeft P u v) (projectRight P p (identity P A)),
      follow P (projectRight P u v) (projectRight P q (identity P B)),
      compose_fibres P (left_fibres P u v) (right_fibres P p (identity P A)),
      compose_fibres P (right_fibres P u v) (right_fibres P q (identity P B))⟩
  rintro ⟨_,p,q,_⟩
  exact .join (.rev (.step p)) (.step q)

end
end WeakUnits.Theta.Positive.CommonSpan
