module
public import WeakUnits.EndomorphismTensor

@[expose] public section

variable {width : Nat}

/-! # From a cancellable pseudo-idempotent to a strict map out of J₂ -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < width} {j : d+1 < width}
noncomputable section


namespace Identities
variable (s : Identities h j x K) {p : Cells.Hom L x x}
  (v : s.tensor.Reduction p) (c : s.tensor.Cancellable p)

def onWords : Step (selectObj x).next (Words d width) L where
  val _ w := (power v w).base
  mult := by
    intro i a b r q t u
    obtain rfl : i = ⟨d,h⟩ := Fin.ext (direction q)
    exact congrArg Tensor.Reduction.base (power_mul v q t u)

def onTwo : Step (s.onWords v).next (indiscrete (Words d width).next) K where
  val b _ := (power v b.src).arrow (power v b.tgt) c
  mult := by
    intro i a b r q t u
    cases q with
    | top k x y z =>
      obtain rfl : i = ⟨d+1,j⟩ := Fin.ext k
      exact ((power v x).arrow_seq (power v y) (power v z) c).symm
    | low q l l' r r' =>
      obtain rfl : i = ⟨d,h⟩ := Fin.ext (direction q)
      apply eq_of_heq
      refine (arrow_power v c q l l' r r').trans ?_
      exact other_output K (low (high h x x x) (power v l).base (power v l').base
        (power v r).base (power v r').base)
        ((s.onWords v).next.joint (low q l l' r r'))
        ((power v l).arrow (power v l') c) ((power v r).arrow (power v r') c)

theorem on_identity {a : (vertex d width).Ends} (t : (Words d width).X a)
    (z : Cells.Hom (indiscrete (Words d width).next) t t) :
    Acts K ⟨d+1,j⟩ rfl (fun _ => Eq) ((s.onTwo v c).val (bd t t) z) := by
  change Acts K ⟨d+1,j⟩ rfl (fun _ => Eq) ((power v t).arrow (power v t) c)
  erw [(power v t).arrow_one c]
  exact s.acts _

end Identities

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
