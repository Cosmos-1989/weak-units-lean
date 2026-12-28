module
public import WeakUnits.EndFrameGenerator

@[expose] public section

variable {width : Nat}

/-! # The first two layers of the strict selector for a point -/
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

def arrows : Step (selectObj x).next (Words d width) L where
  val _ z := Reading.obj Λ E z
  mult := by
    intro i a b r q s t
    obtain rfl : i = ⟨d,h⟩ := Fin.ext (direction q)
    exact Reading.obj_mul Λ E q s t

def faces : Step (arrows u v w E).next (Faces d width) K where
  val b t := Reading.face Λ E b t
  mult := by
    intro i a b r q s t
    cases q with
    | top k l₀ m n =>
      obtain rfl : i = ⟨d+1,j⟩ := Fin.ext k
      exact eq_of_heq (Reading.face_v Λ E l₀ m s j n t)
    | low q b b' c c' =>
      obtain rfl : i = ⟨d,h⟩ := Fin.ext (direction q)
      apply eq_of_heq
      refine (Reading.face_h Λ E q b b' c c' s t).trans ?_
      exact other_output K (low (high h x x x) (Reading.obj Λ E b) (Reading.obj Λ E b')
        (Reading.obj Λ E c) (Reading.obj Λ E c'))
        ((arrows u v w E).next.joint (low q b b' c c')) (Reading.face Λ E _ s) (Reading.face Λ E _ t)


end EndFrame

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
