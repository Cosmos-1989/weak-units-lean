module
public import WeakUnits.EndFrameLaws

@[expose] public section

variable {width : Nat}

/-! # Unit classes in the middle dimension -/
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


def Good {Y : Layer K.next} (j : d+1 < width) (l : d+2 < width) (p : Cells.Hom L x x) (b : Cells.Hom K p p) :=
  Acts K ⟨d+1,j⟩ rfl (Adjacent Y ⟨d+2,l⟩ rfl (fun _ => Eq)) b

include u in
theorem good_iff (b : Cells.Hom K p p) :
    IsIdentity (down F) (bd x x) p (OneMap.node Y b) ↔ Good (Y := Y) j l p b :=
  point_acts (F := down F) (adjacent_last _ u.correct) b

include v in
theorem change {f g : Cells.Hom K p p} (k : Iso (category u p p) f g)
    (z : Good (Y := Y) j l p f) : Good (Y := Y) j l p g := by
  constructor
  · intro q b
    obtain ⟨t⟩ := (iso_iff u _ _).mp (z.1 q b)
    exact (iso_iff u _ _).mpr ⟨((vert u v).iso k.symm (.refl b)).trans t⟩
  intro q b
  obtain ⟨t⟩ := (iso_iff u _ _).mp (z.2 q b)
  exact (iso_iff u _ _).mpr ⟨((vert u v).iso (.refl b) k.symm).trans t⟩

include w in
theorem good_h {f : Cells.Hom K p p} {g : Cells.Hom K q q}
    (z : Good (Y := Y) j l p f) (m : Good (Y := Y) j l q g) :
    Good (Y := Y) j l (L.op (high h x x x) p q)
      (K.op (low (high h x x x) p p q q) f g) := by
  let r := high h x x x
  let s := low r p p q q
  have i := (marked_identity v.marks p _).mpr ((good_iff u f).mpr z)
  have n := (marked_identity v.marks q _).mpr ((good_iff u g).mpr m)
  have k := w.closed a (0 : Fin 2) _ _ i n
  have e : String.mul (N := Native.constant Y (site 0)) s (OneMap.node Y f) (OneMap.node Y g) =
      OneMap.node Y (K.op s f g) :=
    String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)
  have y := String.bead_mul (N := extend l (Native.constant Y (site 0))) (x := (theta 1).pt)
    r (OneMap.node Y f) (OneMap.node Y g)
  apply (good_iff u _).mp
  apply (marked_identity v.marks (L.op r p q) _).mp
  exact (congrArg ((down F (bd x x)).has (0 : Fin 2))
    (y.trans (congrArg (String.bead (N := extend l (Native.constant Y (site 0))) (x := (theta 1).pt)
      (b := bd (L.op r p q) (L.op r p q))) e))).mp k

end EndFrame

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
