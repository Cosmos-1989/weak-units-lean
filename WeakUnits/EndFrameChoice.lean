module
public import WeakUnits.EndFrameCells

@[expose] public section

variable {width : Nat}

/-! # The strict point selector and its markings -/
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

def realizeChoice (e : Acts L ⟨d,h⟩ rfl (Binary.adjacent2 K Y j l) p) : Choice3 h j l x Y where
  arrows := arrows u v w E
  faces := faces u v w E
  cells := cells u v w E
  units := by
    intro b t
    rw [← Binary.two_related u v]
    apply all_words h (arrows u v w E) _ t
    intro r
    rw [Binary.two_related u v]
    exact e
  loops _ t q := Reading.loop Λ E t q
  top := by
    intro b q
    change Acts Y ⟨d+2,l⟩ rfl (fun _ => Eq) (a := (arrows u v w E).next.map b)
      (x := (faces u v w E).val b q) (Reading.top Λ E b q q).to
    erw [Reading.top_id Λ E q]
    exact id_acts u _

def selected (x : A.X a) : Cells.Hom L x x := (w.unit x).node 0 (Nat.le_refl _)

theorem selected_acts (x : A.X a) :
    IsIdentity F a x (AtTwo.node Y l (selected u v w x)) :=
  (congrArg (IsIdentity F a x) (String.point_empty (w.unit x))).mpr (w.unit_acts x)

end EndFrame

def choose3 (x : A.X a) : Choice3 h j l x Y :=
  let p := EndFrame.selected u v w x
  let e := EndFrame.selected_acts u v w x
  let g := Classical.choice (EndFrame.has_generator u v w (p := p) ((w.weak_at _).mpr e))
  EndFrame.realizeChoice u v w g ((point_acts (F := F) (Binary.two_related u v) p).mp e)

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
