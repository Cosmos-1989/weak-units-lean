module
public import WeakUnits.ColouredProducts
public import WeakUnits.LowerLaws

@[expose] public section

/-! # Occurrence names under associativity and interchange -/

namespace WeakUnits.Rewriting.Marked.Colour
open Cube Axis

variable {P : Rules} {Z : Three P} {I J K L : Type} {a b c u : Cell3 Z} {d : Axis}
    {p : Script Z I} {q : Script Z J} {r : Script Z K} {s : Script Z L}

theorem equal_colours (h : Realizes p a) (k : Realizes q b) (f : I → J)
    (w : eval h f = eval k id) : Identifies p q f := by
  obtain ⟨_,w⟩ := Cell3.eq.mp w
  change Exchange3 (paint (repaint f p)) (paint (repaint id q)) at w
  rw [show repaint id q = q from eq_of_parts (by simp) (by simp)] at w
  exact reflect w

def regroup : (I ⊕ J) ⊕ K → I ⊕ (J ⊕ K)
  | .inl (.inl i) => .inl i
  | .inl (.inr j) => .inr (.inl j)
  | .inr k => .inr (.inr k)

def transpose : (I ⊕ J) ⊕ (K ⊕ L) → (I ⊕ K) ⊕ (J ⊕ L)
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr j) => .inr (.inl j)
  | .inr (.inl k) => .inl (.inr k)
  | .inr (.inr l) => .inr (.inr l)

/-- The associator never changes the leaf that supplied an event. -/
theorem regrouping (h : Realizes p a) (k : Realizes q b) (l : Realizes r c)
    (e : d.Fits a.src b.src) (g : d.Fits b.src c.src) :
    Identifies (d.packed c.src (d.lower a b).dst (d.packed b.src a.dst p q) r)
      (d.packed (d.lower b c).src a.dst p (d.packed c.src b.dst q r)) regroup := by
  apply equal_colours ((h.product k e).product l (e.left_triple g))
    (h.product (k.product l g) (e.right_triple g))
  rw [product (h.product k e) l (e.left_triple g),product h (k.product l g) (e.right_triple g),
    product h k e,product k l g]
  exact Axis.assoc e g

/-- Interchange transposes the slot indices and keeps the name inside each slot. -/
theorem transposing (h : Realizes p a) (k : Realizes q b) (l : Realizes r c)
    (m : Realizes s u) (e : vertical.Fits a.src b.src) (g : vertical.Fits c.src u.src) :
    Identifies
      (horizontal.packed (vertical.lower c u).src (vertical.lower a b).dst
        (vertical.packed b.src a.dst p q) (vertical.packed u.src c.dst r s))
      (vertical.packed (horizontal.lower b u).src (horizontal.lower a c).dst
        (horizontal.packed c.src a.dst p r) (horizontal.packed u.src b.dst q s)) transpose := by
  apply equal_colours ((h.product k e).product (l.product m g) (hfit _ _))
    ((h.product l (hfit _ _)).product (k.product m (hfit _ _)) (e.stacked g))
  rw [product (h.product k e) (l.product m g) (hfit _ _),
    product (h.product l (hfit _ _)) (k.product m (hfit _ _)) (e.stacked g),
    product h k e,product l m g,product h l (hfit _ _),product k m (hfit _ _)]
  exact Axis.middle e g

end WeakUnits.Rewriting.Marked.Colour
