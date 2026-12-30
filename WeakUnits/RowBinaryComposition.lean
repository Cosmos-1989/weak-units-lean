module
public import WeakUnits.RowBinaryValues
public import WeakUnits.FibreMultiplication

@[expose] public section

/-! # Composition recovered from the long edge agrees with the strict hom multiplication -/
namespace WeakUnits.Cells.Native.ModelFor.RowProduct
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (root face marks atLevel alongFace)
open ModelFor.Spine (zero Leg vertexAt)
open Unital.Blocks (pick)
open Disks (globes)
noncomputable section
variable {n : Nat} {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {x y z : A.X PUnit.unit} {s t : (theta n).Obj}
    {P : Space (site n)} {D : Marking (globes n) P}
open ModelFor.Horizontal (diagram)
open ModelFor.Spine (asLeg asLeg_inj asLeg_face)
open Shift.Homs (H)
variable {U T : Model n}
open ModelFor.Endpoints (hom inc name source target edge as_name)
open Unital.Extension.Pin (segment unitStep)
open Rect.Prolong.Tables (Face)
open ModelFor.Spine (act Value edgeAt)
variable (p : Arrow U (hom r x y)) (q : Arrow U (hom r y z))
theorem width (k : Nat) : 0 + 1 + k ≤ k + 1 := by omega

theorem long_edge :
    (triangle r p q).seq (alongFace (root r) diagonal) =
      (Shift.Homs.compose r (width n) p q).seq (inc r x z) := by
  apply asLeg_inj
  rw [asLeg_face,Endpoints.edge,Shift.Homs.value]
  apply Marking.Hom.ext
  apply Mor.ext
  intro t k v
  refine (Spine.act_seq _ diagonal v).symm.trans ?_
  rw [labels r p q v]
  exact diagonal_value r _ _

theorem multiplication :
    (triangle r p q).seq (alongFace (root r) diagonal) =
      ((Globular.Products.pair p q).seq (Shift.Homs.multiply r (width n) x y z)).seq (inc r x z) :=
  (long_edge r p q).trans (congrArg (fun f => Globular.Arrow.seq f (inc r x z))
    (Shift.Homs.on_pairs r (width n) p q).symm)

theorem recognize (a : Arrow U (atLevel (root r) 2))
    (c : ∀ i, a.seq (alongFace (root r) (pick i)) = vertices r x y z i)
    (d : ∀ i, a.seq (alongFace (root r) (unitStep i)) = sides r p q i)
    (b : Arrow U (hom r x z)) :
    a.seq (alongFace (root r) diagonal) = b.seq (inc r x z) ↔
      b = Shift.Homs.compose r (width n) p q := by
  have e : a = triangle r p q :=
    Spine.universal _ _ (start r p q) (finish r p q) a c d
  rw [e,long_edge]
  exact ⟨fun h => Endpoints.cancel r h.symm,fun h => congrArg (fun f =>
    Globular.Arrow.seq f (inc r x z)) h.symm⟩

end
end WeakUnits.Cells.Native.ModelFor.RowProduct
