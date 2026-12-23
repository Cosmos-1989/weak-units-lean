module
public import WeakUnits.IntrinsicFirst

@[expose] public section

/-! # The two outer tests using only strict maps of cells -/
namespace WeakUnits.Cells.Native.Labels.Arrays
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Rect.Prolong.Tables (ProductCompatible)
open PointModel
variable {B : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < 4} {j : d+1 < 4}
noncomputable section

namespace AtTwo
variable {L : Layer A.next} {K : Layer L.next} {Y : Layer K.next} {j : d+1 < 4} {l : d+2 < 4}
  {F : FamilyOf (n := 3) (extend h (extend j (extend l (Native.constant Y (site 0)))))}
  {k : ProductCompatible (down (down (down F)))}
  (u : LayerTest (n := 0) (down (down F)) k)
  (v : LayerTest (n := 1) (down F) u.products)

def Test (h : d < 4) (j : d+1 < 4) (l : d+2 < 4) (Y : Layer K.next) : Prop :=
  ∀ a (x : A.X a), ∃ p : Cells.Hom L x x, ∃ t : Choice2 j l p Y, Algebraic h j l p t

include u v in
theorem cellwise (w : ∀ a, Closed h (down F) a) : Admits F ↔ Test h j l Y := by
  constructor
  · intro g a x
    obtain ⟨p,hp⟩ := g.units a x
    let f := p.node 0 (Nat.le_refl _)
    exact ⟨f,(intrinsic_cells u v (g.closed a) f).1.mp
      ((congrArg (WeakAt (U := F) (g.closed a)) (String.point_empty p)).mpr hp)⟩
  intro b
  refine ⟨w,?_⟩
  intro a x
  obtain ⟨p,hp⟩ := b a x
  exact ⟨node Y l p,(intrinsic_cells u v (w a) p).1.mpr hp⟩
end AtTwo

namespace AtThree
variable {L : Layer A.next} {K : Layer L.next} {Y : Layer K.next} {Z : Layer Y.next}
    {j : d+1 < 4} {l : d+2 < 4} {o : d+3 < 4}
    {F : FamilyOf (n := 4) (extend h (extend j (extend l (extend o (Native.constant Z (site 0))))))}
    {k : ProductCompatible (down (down (down (down F))))}
    (u : LayerTest (n := 0) (down (down (down F))) k)
    (v : LayerTest (n := 1) (down (down F)) u.products)
    (c : LayerTest (n := 2) (down F) v.products)

def Test (h : d < 4) (j : d+1 < 4) (l : d+2 < 4) (o : d+3 < 4) (Z : Layer Y.next) : Prop :=
  ∀ a (x : A.X a), ∃ p : Cells.Hom L x x, ∃ t : Choice3 j l o p Z, Algebraic h j l o p t

include u v c in
theorem cellwise (w : ∀ a, Closed h (down F) a) : Admits F ↔ Test h j l o Z := by
  constructor
  · intro g a x
    obtain ⟨p,hp⟩ := g.units a x
    let f := p.node 0 (Nat.le_refl _)
    exact ⟨f,(intrinsic_cells u v c (g.closed a) f).1.mp
      ((congrArg (WeakAt (U := F) (g.closed a)) (String.point_empty p)).mpr hp)⟩
  intro b
  refine ⟨w,?_⟩
  intro a x
  obtain ⟨p,hp⟩ := b a x
  exact ⟨node Z l o p,(intrinsic_cells u v c (w a) p).1.mpr hp⟩
end AtThree

end
end WeakUnits.Cells.Native.Labels.Arrays
