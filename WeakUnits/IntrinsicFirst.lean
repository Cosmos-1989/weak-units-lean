module
public import WeakUnits.ThreeIntrinsic

@[expose] public section

/-! # Removing marked diagrams from the two innermost tests -/
namespace WeakUnits.Cells.Native.Labels.Arrays
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Rect.Prolong.Tables (ProductCompatible)
open PointModel
variable {B : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < 4} {j : d+1 < 4}
noncomputable section

namespace AtZero
theorem cellwise {F : FamilyOf (n := 1) (extend h (Native.constant L (site 0)))} :
    Admits F ↔ HasUnits L ⟨d,h⟩ rfl (fun _ => Eq) := by
  constructor
  · intro g a x
    obtain ⟨p,hp⟩ := g.units a x
    exact ⟨p,(acts (D := F) (g.closed a) p).mp hp⟩
  intro b
  refine ⟨fun _ i => Fin.elim0 i,?_⟩
  intro a x
  obtain ⟨p,hp⟩ := b a x
  exact ⟨p,(acts (D := F) _ p).mpr hp⟩
end AtZero

namespace AtOne
variable {F : FamilyOf (n := 2) (extend h (extend j (Native.constant K (site 0))))}
    {k : ProductCompatible (down (down F))} (u : LayerTest (n := 0) (down F) k)

def Test (h : d < 4) (j : d+1 < 4) (K : Layer L.next) : Prop :=
  ∀ a (x : A.X a), ∃ p : Cells.Hom L x x, ∃ e : Cells.Hom K p p,
    Acts K ⟨d+1,j⟩ rfl (fun _ => Eq) e ∧ Algebraic h j p e

include u in
theorem intrinsic_cells (w : Closed h (down F) a) (p : Cells.Hom L x x) :
    WeakAt (U := F) w (OneMap.node K p) ↔ ∃ e : Cells.Hom K p p,
      Acts K ⟨d+1,j⟩ rfl (fun _ => Eq) e ∧ Algebraic h j p e := by
  rw [algebraic u]
  refine ⟨fun r => ⟨atUnit u p,actual u p,r⟩,?_⟩
  rintro ⟨e,i,r⟩
  have q : e = atUnit u p := ((actual u p).2 _ e).symm.trans (i.1 _ _)
  exact q ▸ r

include u in
theorem cellwise (w : ∀ a, Closed h (down F) a) : Admits F ↔ Test h j K := by
  constructor
  · intro g a x
    obtain ⟨p,hp⟩ := g.units a x
    let f := p.node 0 (Nat.le_refl _)
    exact ⟨f,(intrinsic_cells u (g.closed a) f).mp
      ((congrArg (WeakAt (U := F) (g.closed a)) (String.point_empty p)).mpr hp)⟩
  intro b
  refine ⟨w,?_⟩
  intro a x
  obtain ⟨p,hp⟩ := b a x
  exact ⟨OneMap.node K p,(intrinsic_cells u (w a) p).mpr hp⟩
end AtOne

end
end WeakUnits.Cells.Native.Labels.Arrays
