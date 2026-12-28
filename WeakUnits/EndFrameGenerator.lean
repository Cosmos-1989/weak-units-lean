module
public import WeakUnits.EndFrameWord

@[expose] public section

variable {width : Nat}

/-! # Constructing the generator by translating along a weak unit -/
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



variable (D : Choice2 j l p Y)
  (e : WeakAt (U := F) (w.closed a) (AtTwo.node Y l p))

include e in
theorem onto (s t : Cells.Hom L x x)
    (z : ((frame u v w x).hom ((frame u v w x).prod s p) ((frame u v w x).prod t p)).Obj) :
    ∃ b : Cells.Hom K s t, Nonempty (Iso _ ((hor u v w).obj b (factor D)) z) := by
  obtain ⟨b,m,z'⟩ := (AtTwo.full_right u v (w.closed a) p D e s t).1 z
  obtain ⟨i⟩ := (iso_iff u _ _).mp z'
  exact ⟨b,⟨((hor u v w).iso (.refl b) (wordIso u D (letter _) m)).trans i⟩⟩

include e in
theorem has_generator : Nonempty (Frame.Generator (units u v w x) p) := by
  let D := choose2 u v p
  obtain ⟨f,g,r,s⟩ := ((AtTwo.algebraic u v (w.closed a) p D).mp e).1
  exact ⟨⟨factor D,D.units _ _,f,g,r,s,full u v w D e,onto u v w D e⟩⟩


end EndFrame

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
