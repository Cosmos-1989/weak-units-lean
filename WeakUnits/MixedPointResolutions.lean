module
public import WeakUnits.MixedRecursion
public import WeakUnits.NativeTwoSelection

@[expose] public section

variable {width : Nat}

/-! # Product compatibility for each free resolution of a point -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < width} {j : d+1 < width}
noncomputable section

open Mixed (Ready extend_ready)

theorem one_ready (A : Layer S) (h : d < width) (a : B) :
    Ready width d 1 (Mixed.factor (one A h a)) :=
  extend_ready (layer (A := A) base h) (Mixed.ground _) a

theorem two_ready (A : Layer S) (h : d < width) (j : d+1 < width) (a : B) :
    Ready width d 2 (Mixed.factor (two A h j a)) :=
  extend_ready (layer (A := A) (one_resolved j (fun b => ⟨gen A b⟩)) h)
    (one_ready (level A) j) a

theorem three_ready (A : Layer S) (h : d < width) (j : d+1 < width) (k : d+2 < width) (a : B) :
    Ready width d 3 (Mixed.factor (three A h j k a)) :=
  extend_ready (layer (A := A) (two_resolved j k (fun b => ⟨gen A b⟩)) h)
    (two_ready (level A) j k) a

theorem good_point {n : Nat} {N : System A.next (site n)}
    {F : FamilyOf (n := n+1) (extend h N)} {P : Space (site n)}
    {M : Marking (Disks.globes n) P}
    (g : d+1+n ≤ width) (u : ∀ b, Ready width (d+1) n (Mixed.factor (down F b)))
    (p : Selector.Point M) (v : Ready width (d+1) n (Mixed.factor M)) : GoodPoint F x M :=
  ⟨p,fun _ => Mixed.pair g v (u _),fun _ => Mixed.pair g (u _) v⟩

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
