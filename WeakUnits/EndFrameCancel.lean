module
public import WeakUnits.EndFrameUnits

@[expose] public section

variable {width : Nat}

/-! # Full faithfulness for both vertical translations -/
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


include v in
theorem weak {b : Cells.Hom K p p} (z : Good (Y := Y) j l p b) :
    WeakAt (U := down F) (v.closed (bd x x)) (OneMap.node Y b) :=
  (v.weak_at _).mpr ((good_iff u _).mpr z)

theorem left (q : Cells.Hom L x x) {b : Cells.Hom K p p} (z : Good (Y := Y) j l p b) :
    FullOn ((vert u v (r := q)).left b) :=
  fun s t => AtOne.full_left u (v.closed (bd x x)) b (weak u v z) s t

theorem right (q : Cells.Hom L x x) {b : Cells.Hom K p p} (z : Good (Y := Y) j l p b) :
    FullOn ((vert u v (p := q)).right b) :=
  fun s t => AtOne.full_right u (v.closed (bd x x)) b (weak u v z) s t

def units (x : A.X a) : Frame.Units (frame u v w x) where
  good := Good (Y := Y) j l
  existsAt p := ⟨firstCell u v p,(good_iff u _).mp (first_is_unit u v p)⟩
  move := change u v
  reduce := fun {_ b} k => (iso_iff u _ _).mp (k.1 _ b)
  tensor := good_h u v w
  left := fun i p => left u v p i
  right := fun i p => right u v p i

end EndFrame

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
