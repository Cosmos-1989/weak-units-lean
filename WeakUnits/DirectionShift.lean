module
public import WeakUnits.FiniteTower

@[expose] public section

/-! # Restricting strict globular products along an interval of directions -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
variable {B C : Type} {n d e w v : Nat} {S : Signature B d w} {T : Signature C e v}
/-- A change of depth with a boundary map. A retained direction is
numbered relative to the first retained layer. -/
structure Shift (S : Signature B d w) (T : Signature C e v) where
  offset : Nat
  depth : e = d + offset
  fits : w + offset ≤ v
  wall : B → C
  joint : ∀ {i : Fin w} {a b c}, S.P i a b c →
    T.P ⟨i.val + offset, by have := i.isLt; omega⟩ (wall a) (wall b) (wall c)

namespace Shift
variable (f : Shift S T)

def dir (i : Fin w) : Fin v :=
  ⟨i.val + f.offset, by have := f.fits; omega⟩

theorem increasing {i j : Fin w} (h : i < j) : f.dir i < f.dir j :=
  Nat.add_lt_add_right h _

theorem current {i : Fin w} (h : i.val = d) : (f.dir i).val = e := by
  change i.val + f.offset = e
  have := f.depth
  omega

def layer (L : Layer T) : Layer S where
  X a := L.X (f.wall a)
  op p := L.op (f.joint p)
  laws := by
    constructor
    · intro _ _ _ _ _ _ _ p q r s
      exact L.laws.1 (f.joint p) (f.joint q) (f.joint r) (f.joint s)
    · intro _ _ _ _ _ _ _ _ _ _ _ ij p q r s t u
      exact L.laws.2 (f.increasing ij) (f.joint p) (f.joint q) (f.joint r)
        (f.joint s) (f.joint t) (f.joint u)

def next (L : Layer T) : Shift (f.layer L).next L.next where
  offset := f.offset
  depth := by have := f.depth; omega
  fits := f.fits
  wall b := bd (A := L) (a := f.wall b.wall) b.src b.tgt
  joint := by
    intro i a b c p
    cases p with
    | low u => exact .low (f.joint u) _ _ _ _
    | top hi => exact .top (f.current hi) _ _ _

def atWall (a : C) (z : e + n ≤ v) : Shift (initial n) T where
  offset := e
  depth := (Nat.zero_add e).symm
  fits := by omega
  wall _ := a
  joint p := False.elim p

end Shift

end
end WeakUnits.Cells.Native
