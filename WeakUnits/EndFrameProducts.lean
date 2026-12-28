module
public import WeakUnits.EndFrameHoms

@[expose] public section

variable {width : Nat}

/-! # The two bifunctors on the ordinary hom categories -/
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


include w in
theorem products {i : Fin 1} {r₀ s₀ : Cells.Hom L x x}
    (f : ((extend l (Native.constant Y (site 0))).atShape ((Disks.globes 1).upper i)).X (bd p q))
    (g : ((extend l (Native.constant Y (site 0))).atShape ((Disks.globes 1).upper i)).X (bd r₀ s₀))
    (c : (down (down F) (bd p q)).has i f) (b : (down (down F) (bd r₀ s₀)).has i g) :
    (down (down F) _).has i
      (String.mul (low (high h x x x) p q r₀ s₀) f g) :=
  (low_marks (U := down F) (high h x x x) i f g).mpr (w.closed a i.succ _ _ c b)

include w in
theorem hor_pair (f : Cells.Hom K p q) (g : Cells.Hom K r s) :
    let c := low (high h x x x) p q r s
    Y.op (low c f f g g) (u.unit f) (u.unit g) = u.unit (K.op c f g) := by
  let c := low (high h x x x) p q r s
  have m := products u v w (p := p) (q := q) (r₀ := r) (s₀ := s) (i := 0) _ _
    ((marked_identity u.marks f _).mpr (u.unit_acts f))
    ((marked_identity u.marks g _).mpr (u.unit_acts g))
  have r := (marked_identity u.marks (K.op c f g) _).mp
    ((congrArg ((down (down F) _).has (0 : Fin 1))
      (String.bead_mul (N := Native.constant Y (site 0)) (x := (theta 0).pt)
        c (u.unit f) (u.unit g))).mp m)
  unfold IsIdentity at r
  rw [ground_eq] at r
  exact is_id u r

def vert : Bifunctor (category u p q) (category u q r) (category u p r) where
  obj := K.op (high j p q r)
  map := fun {a b c d} => Y.op (low (high j p q r) a b c d)
  one := vert_pair u v
  mul := by
    intro a b c f g i l₀ m n o
    let y := high j p q r
    exact Y.laws.2 (i := ⟨d+1,j⟩) (j := ⟨d+2,l⟩) (Nat.lt_succ_self _)
      (high l a b c) (high l f g i) (low y a c f i) (low y a b f g)
      (low y b c g i) (high l _ _ _) l₀ m n o

def hor : Bifunctor (category u p q) (category u r s)
    (category u (L.op (high h x x x) p r) (L.op (high h x x x) q s)) where
  obj := K.op (low (high h x x x) p q r s)
  map := fun {a b c d} => Y.op (low (low (high h x x x) p q r s) a b c d)
  one := hor_pair u v w
  mul := by
    intro a b c f g i l₀ m n o
    let y := low (high h x x x) p q r s
    exact Y.laws.2 (i := ⟨d,h⟩) (j := ⟨d+2,l⟩) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
      (high l a b c) (high l f g i) (low y a c f i) (low y a b f g)
      (low y b c g i) (high l _ _ _) l₀ m n o

def frame (x : A.X a) : Frame where
  Obj := Cells.Hom L x x
  prod := L.op (high h x x x)
  assoc := L.laws.1 (high h x x x) (high h x x x) (high h x x x) (high h x x x)
  hom := category u
  vert := vert u v
  hor := hor u v w

end EndFrame

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
