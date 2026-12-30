module
public import WeakUnits.MarkedCompositionClass

@[expose] public section

/-! # Both ways of composing a triple of marked maps -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open Realization (realize send)
open Labels.Arrays (pairAt table Closed strict_value)
open Disks (globes)
open RealizedProduct (Same)
variable (r : U.Recursive) {P : Space (site n)} {M : Marking (globes n) P}

variable {i j k l : A.X a}
    (f : Marking.Hom M (U.marks (bd i j))) (g : Marking.Hom M (U.marks (bd j k)))
    (b : Marking.Hom M (U.marks (bd k l)))

theorem combine_app (c : Closed h U.marks a) (t : (theta n).Obj)
    (m : Nat) (v : (P.obj t).obj m) :
    ((combine c f g).map.val t).app (m := m) v =
      Cells.times (U.system.atShape t) ⟨d,h⟩ rfl ((f.map.val t).app (m := m) v) ((g.map.val t).app (m := m) v) :=
  strict_value (t := t) (x := i) (y := j) (z := k) c (Marking.Hom.unit _)
    (Marking.Hom.unit _) ((f.map.val t).app (m := m) v) ((g.map.val t).app (m := m) v)

theorem assoc_strict (c : Closed h U.marks a) :
    combine c (combine c f g) b = combine c f (combine c g b) := by
  apply Marking.Hom.ext
  apply Mor.ext
  intro t m v
  rw [combine_app,combine_app,combine_app,combine_app]
  exact (U.system.atShape t).laws.1 (high h i j k) (high h i k l) (high h j k l)
    (high h i j l) _ _ _

include r in
theorem assoc_on_images :
    Same (((((send f).pair (send g)).thenMap (multiply D i j k)).pair
        (send b)).thenMap (multiply D i k l))
      (((send f).pair (((send g).pair (send b)).thenMap (multiply D j k l))).thenMap
        (multiply D i j l)) := by
  have s := ((computes D r f g).fst (send b)).post (multiply D i k l)
  have t := ((computes D r g b).snd (send f)).post (multiply D i j l)
  have v := s.trans (computes D r _ b)
  have w := t.trans (computes D r f _)
  rw [assoc_strict] at v
  exact v.trans w.symm

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
