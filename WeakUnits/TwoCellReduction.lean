module
public import WeakUnits.TwoCellSelector

@[expose] public section

variable {width : Nat}

/-! # Recovering a cancellable pseudo-idempotent from a weak unit -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < width} {j : d+1 < width}
noncomputable section

variable {F : FamilyOf (n := 2) (extend h (extend j (Native.constant K (site 0))))}
  {k : ProductCompatible (down (down F))}
  (u : LayerTest (n := 0) (down F) k) (w : Closed h (down F) a)


theorem actual (p : Cells.Hom L x x) :
    Acts K ⟨d+1,j⟩ rfl (fun _ => Eq) (AtOne.atUnit u p) := by
  have g := u.unit_acts p
  unfold IsIdentity at g
  rw [ground_eq] at g
  exact g

include w in
theorem actual_pair (p q : Cells.Hom L x x) :
    K.op (low (high h x x x) p p q q) (AtOne.atUnit u p) (AtOne.atUnit u q) =
      AtOne.atUnit u (L.op (high h x x x) p q) := by
  have g := w (0 : Fin 1) _ _
    ((marked_identity u.marks p _).mpr (u.unit_acts p))
    ((marked_identity u.marks q _).mpr (u.unit_acts q))
  have r := (marked_identity u.marks (L.op (high h x x x) p q) _).mp
    ((congrArg ((down F (bd x x)).has (0 : Fin 1))
      (String.bead_mul (N := Native.constant K (site 0)) (x := (theta 0).pt)
        (high h x x x) (AtOne.atUnit u p) (AtOne.atUnit u q))).mp g)
  unfold IsIdentity at r
  rw [ground_eq] at r
  exact ((actual u _).2 _ _).symm.trans (r.1 _ _)

def ids (x : A.X a) (w : Closed h (down F) a) : Identities h j x K :=
  ⟨AtOne.atUnit u,actual u,actual_pair u w⟩

variable {p : Cells.Hom L x x} (e : WeakAt (U := F) w (OneMap.node K p))

include e in
theorem cancel : (ids u x w).tensor.Cancellable p :=
  fun q t => AtOne.full_right u w p e q t

def reduction (e : WeakAt (U := F) w (OneMap.node K p)) :
    (ids u x w).tensor.Reduction p :=
  ⟨p,Classical.choice ((ids u x w).iso ((AtOne.algebraic u w p).mp e).1)⟩

theorem reduced : (reduction u w e).base = p := rfl

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
