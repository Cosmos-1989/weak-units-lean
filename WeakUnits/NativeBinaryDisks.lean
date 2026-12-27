module
public import WeakUnits.NativeBinaryProfile
public import WeakUnits.NativeDisks

@[expose] public section

/-! # All four binary directions on the nerve of a strict four-dimensional object -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Theta.Positive.PureSite.Binary
open Native.String (bead bin bead_mul)
noncomputable section
variable {B : Type} {n d : Nat} {S : Signature B d} {i : Fin 4} {a b c : B} {A : Layer S}

open PresentsBinary

/-- Inserting a string of outer unary columns turns a direction in the
    remaining site into the corresponding absolute direction. Products
    from previously traversed levels are calculated componentwise. -/
structure Frames (M : System initial.{0} (site 4)) (N : System S (site n)) where
  put : ∀ {a}, (headLayer N).X a → (headLayer M).X PUnit.unit
  above : ∀ {i : Fin 4} {j : Fin n} {a} {x y z : (headLayer N).X a},
    i.val = d + j.val → PresentsBinary N j x y z → PresentsBinary M i (put x) (put y) (put z)
  below : ∀ {i a b c} (p : S.P i a b c) (x : (headLayer N).X a) (y : (headLayer N).X b),
    PresentsBinary M i (put x) (put y) (put ((headLayer N).op p x y))

namespace Frames
variable {M : System initial.{0} (site 4)} {N : System A.next (site n)} {h : d < 4}

def start (M : System initial.{0} (site 4)) : Frames M M where
  put x := x
  above := by
    intro i j a x y z p g
    obtain rfl : i = j := Fin.ext (p.trans (Nat.zero_add _))
    exact g
  below p := False.elim p

def descend (g : Frames M (grow h N)) : Frames M N where
  put x := g.put (raise N h x)
  above := by
    intro i j a x y z p q
    apply g.above (j := j.succ) _ (succ N h q)
    change i.val = d + (j.val+1)
    omega
  below := by
    intro i a b c p x y
    cases p with
    | top hi u v w =>
      obtain rfl : i = ⟨d,h⟩ := Fin.ext hi
      exact g.above (j := 0) rfl (zero N h (u := u) (v := v) (w := w) x y)
    | low k r s t u =>
      have t₀ := g.below k (raise N h (e := bd r s) x) (raise N h (e := bd t u) y)
      rw [raise_mul N h k (r := r) (s := s) (t := t) (u := u)] at t₀
      exact t₀

end Frames

namespace FourNerve
variable (U : Four.{0})

def frames₁ : Frames (all U) (first U) := (Frames.start (all U)).descend
def frames₂ : Frames (all U) (second U) := (frames₁ U).descend
def frames₃ : Frames (all U) (third U) := (frames₂ U).descend
def frames₄ : Frames (all U) (last U) := (frames₃ U).descend

theorem binary {a b c : U.three.Ends} (p : U.three.next.P i a b c)
    (x : U.four.X a) (y : U.four.X b) :
    PresentsBinary (all U) i (j₄ U x) (j₄ U y) (j₄ U (U.four.op p x y)) :=
  (frames₄ U).below p x y

end FourNerve

end
end WeakUnits.Cells.Native
