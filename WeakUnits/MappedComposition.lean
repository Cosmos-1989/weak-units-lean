module
public import WeakUnits.NaturalIdentityLaws

@[expose] public section

/-! # Strict functoriality on a common source of marked maps -/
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

variable (u : Marking.Hom M (U.marks (bd i j))) (v : Marking.Hom M (U.marks (bd j k)))

theorem combine_map :
    (combine (closed r D) u v).seq (arrowAt e (bd i k)) =
      combine (closed s E) (u.seq (arrowAt e (bd i j))) (v.seq (arrowAt e (bd j k))) := by
  apply Marking.Hom.ext
  apply Mor.ext
  intro t m b
  change (p.onNerve.atShape t).val _ (((combine (closed r D) u v).map.val t).app b) =
    ((combine (closed s E) (u.seq (arrowAt e (bd i j))) (v.seq (arrowAt e (bd j k)))).map.val t).app b
  rw [combine_app,combine_app]
  exact (p.onNerve.atShape t).mult (high h i j k) _ _

include r s in
theorem computes_map :
    Same ((((send u).pair (send v)).thenMap (multiply D i j k)).thenMap (e.action (bd i k)))
      (((send u).thenMap (e.action (bd i j))).pair
        ((send v).thenMap (e.action (bd j k))) |>.thenMap
          (multiply E (F.val a i) (F.val a j) (F.val a k))) := by
  refine ((computes D r u v).post _).trans ?_
  have b := computes E s (u.seq (arrowAt e (bd i j))) (v.seq (arrowAt e (bd j k)))
  erw [← combine_map D r e s E u v,Realization.send_comp u (arrowAt e (bd i j)),
    Realization.send_comp v (arrowAt e (bd j k)),
    Realization.send_comp (combine (closed r D) u v) (arrowAt e (bd i k))] at b
  exact b.symm

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
