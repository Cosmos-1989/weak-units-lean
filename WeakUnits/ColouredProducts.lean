module
public import WeakUnits.ColourEvents

@[expose] public section

/-! # Coloured evaluation of lower products in both directions -/

namespace WeakUnits.Rewriting.Marked.Colour
open Cube Axis

variable {P : Rules} {Z : Three P} {I J K L : Type} {a b c u : Cell3 Z} {d : Axis}
    {p : Script Z I} {q : Script Z J} {r : Script Z K} {s : Script Z L}

/-- A coloured evaluation records where each occurrence came from. -/
def path (h : Realizes p a) (f : I → K) : Path3 (copy Z K) :=
  ⟨a.src,a.dst,paint (repaint f p),run (by rw [plain_repaint]; exact h.runs)⟩

def eval (h : Realizes p a) (f : I → K) : Cell3 (copy Z K) := Cell3.ofPath (path h f)

@[simp] theorem eval_src (h : Realizes p a) (f : I → K) : (eval h f).src = a.src := rfl
@[simp] theorem eval_dst (h : Realizes p a) (f : I → K) : (eval h f).dst = a.dst := rfl

theorem identifies_iff (h : Realizes p a) (k : Realizes q a) (f : I → J) :
    Identifies p q f ↔ eval h f = eval k id := by
  rw [eval,eval,Cell3.eq,Path3.agree]
  change _ ↔ a.src = a.src ∧ Exchange3 (paint (repaint f p)) (paint (repaint id q))
  rw [swap_iff,show repaint id q = q from eq_of_parts (by simp) (by simp),and_iff_right rfl]
  rfl

theorem paint_named (w : Slot) (x : Cell P) (p : Script Z I) (i : I → J) (f : J → K) :
    paint (repaint f (w.named x i p)) = w.carry x (paint (repaint (f ∘ i) p)) := by
  induction p with
  | nil => rfl
  | cons v _ ih => exact congrArg (List.cons (paintOne (f (i v.1),w.mount x v.2))) ih

theorem paint_packed (d : Axis) (x y : Cell P) (p : Script Z I) (q : Script Z J)
    (f : I ⊕ J → K) :
    paint (repaint f (d.packed x y p q)) =
      d.steps x y (paint (repaint (f ∘ Sum.inl) p)) (paint (repaint (f ∘ Sum.inr) q)) := by
  have app (s t : Script Z (I ⊕ J)) :
      paint (repaint f (s ++ t)) = paint (repaint f s) ++ paint (repaint f t) := by
    simp only [paint,repaint,List.map_append]
  rw [packed,app,paint_named,paint_named,steps]

theorem product (h : Realizes p a) (k : Realizes q b) (e : d.Fits a.src b.src)
    (f : I ⊕ J → K) :
    eval (h.product k e) f = d.lower (eval h (f ∘ Sum.inl)) (eval k (f ∘ Sum.inr)) := by
  rw [eval,eval,eval,lower_mk _ _ _ e,Cell3.eq]
  exact ⟨src_lower e, by
    change Exchange3 (paint (repaint f (d.packed b.src a.dst p q))) _
    rw [paint_packed]
    exact .refl _⟩

end WeakUnits.Rewriting.Marked.Colour
