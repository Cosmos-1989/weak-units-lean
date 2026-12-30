module
public import WeakUnits.MappedComposition

@[expose] public section

/-! # Preservation of realized composition by strict maps preserving inner marks -/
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
variable {C : Type} {T : Signature C d w} {A' : Layer T}
    {q : FaceMap S T} {F : Step q A A'} {V : Tower w A'.next n}
    {p : Strict F.next U V} (e : p.Marked) (s : V.Recursive) (E : Binary h V (q.map a))
    {i j k : A.X a}
open Labels (arrowAt)

variable (i j k : A.X a)

def mapPair : Transform ((H U i j).prod (H U j k))
    ((H V (F.val a i) (F.val a j)).prod (H V (F.val a j) (F.val a k))) :=
  (((H U i j).fst (H U j k)).thenMap (e.action (bd i j))).pair
    (((H U i j).snd (H U j k)).thenMap (e.action (bd j k)))

include r s in
theorem multiplication_natural :
    Same ((multiply D i j k).thenMap (e.action (bd i k)))
      ((mapPair e i j k).thenMap (multiply E (F.val a i) (F.val a j) (F.val a k))) := by
  let P := U.marks (bd i j)
  let Q := U.marks (bd j k)
  let b := (send (Selector.first P Q)).pair (send (Selector.second P Q))
  have v : ∀ t, HEquiv (b.val t) :=
    (Selector.compatible_family U.marks r.products (bd i j) (bd j k)).pair
  apply (Entire.into_equiv (f := b) v
    (Realization.complete (V.marks (bd (F.val a i) (F.val a k)))).fibrant.injective).one
  exact computes_map D r e s E (Selector.first P Q) (Selector.second P Q)

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
