module
public import WeakUnits.EndFrameSteps

@[expose] public section

variable {width : Nat}

/-! # The three strict products on the indiscrete last layer -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < width} {j : d+1 < width}
noncomputable section

variable {Y : Layer K.next} {l : d+2 < width}

variable {F : FamilyOf (n := 3) (extend h (extend j (extend l (Native.constant Y (site 0)))))}
  {k : ProductCompatible (down (down (down F)))}
  (u : LayerTest (n := 0) (down (down F)) k)
  (v : LayerTest (n := 1) (down F) u.products)
  (w : LayerTest (n := 2) F v.products)

open WeakUnits.Tiles (Frame Bifunctor FullOn)
namespace EndFrame
variable {p q r s t z : Cells.Hom L x x}


variable (E : Frame.Generator (units u v w x) p)

local notation "Λ" => laws u v w x

def cells : Step (faces u v w E).next (indiscrete (Faces d width).next) Y where
  val b _ := (Reading.top Λ E b.wall b.src b.tgt).to
  mult := by
    intro i a b r q _ _
    cases q with
    | top k b c d₀ =>
      obtain rfl : i = ⟨d+2,l⟩ := Fin.ext k
      exact congrArg Iso.to (Reading.top_seq Λ E b c d₀)
    | low q a a' b b' =>
      cases q with
      | top k r s t =>
        obtain rfl : i = ⟨d+1,j⟩ := Fin.ext k
        apply eq_of_heq
        refine (Reading.top_v Λ E r s a a' j t b b').trans ?_
        exact other_output Y (low (high j (Reading.obj Λ E r) (Reading.obj Λ E s) (Reading.obj Λ E t))
          (Reading.face Λ E _ a) (Reading.face Λ E _ a') (Reading.face Λ E _ b) (Reading.face Λ E _ b'))
          ((faces u v w E).next.joint (low (high j r s t) a a' b b'))
          (Reading.top Λ E _ a a').to (Reading.top Λ E _ b b').to
      | low q r r' s s' =>
        obtain rfl : i = ⟨d,h⟩ := Fin.ext (direction q)
        apply eq_of_heq
        refine (Reading.top_h Λ E q r r' s s' a a' b b').trans ?_
        exact other_output Y (low (low (high h x x x)
          (Reading.obj Λ E r) (Reading.obj Λ E r') (Reading.obj Λ E s) (Reading.obj Λ E s'))
          (Reading.face Λ E _ a) (Reading.face Λ E _ a') (Reading.face Λ E _ b) (Reading.face Λ E _ b'))
          ((faces u v w E).next.joint (low (low q r r' s s') a a' b b'))
          (Reading.top Λ E _ a a').to (Reading.top Λ E _ b b').to


end EndFrame

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
