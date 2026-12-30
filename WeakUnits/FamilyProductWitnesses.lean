module
public import WeakUnits.SelectedFrame
public import WeakUnits.StrictProductNerve

@[expose] public section

/-! # Following the multiplication graph down the successive selected families -/
namespace WeakUnits.Cells.Family
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath
open StrictTower.Globes (Joins)
noncomputable section
variable {B T : Type} {n d k l : Nat} {S : Signature B d} {R : Signature T d}
    {K : SetPre (theta 4)}

/-- Reading at a fixed test globe in an inner hom. -/
def Traces (F : Family S n) (x : (theta n).Obj)
    (emit : ∀ a, (F.nerve a).obj x → K.obj (disk 4 k)) : Prop :=
  ∀ ⦃i a b c⦄ (h : S.P i a b c) (u v),
    Joins 4 k i.val K (emit a u) (emit b v) (emit c (F.act h u v))

variable {F : Family S n} {x : (theta n).Obj}
    {emit : ∀ a, (F.nerve a).obj x → K.obj (disk 4 k)}

theorem Traces.pull (h : Traces (k := k) (K := K) F x emit) (f : FaceMap R S) :
    Traces (k := k) (K := K) (F.pull f) x (fun a t => emit (f.map a) t) :=
  fun ⦃_ _ _ _⦄ p u v => h (f.joint p) u v

variable {G : Family S (n+1)} {y : (theta n).Obj}
    {send : ∀ a, (G.nerve a).obj (susp (C := theta n) y) → K.obj (disk 4 k)}

/-- In a lower direction use the already established product graph.
In the new direction the Segal spine supplies the missing triangle. -/
theorem Traces.next (h : Traces (k := k) (K := K) G (susp (C := theta n) y) send)
    (step : ∀ a u v w, Triangle (C := theta n) (G.nerve a) y u v w →
      Joins 4 k d K (send a u) (send a v) (send a w)) :
    Traces (k := k) (K := K) G.next y (fun a t => send a.wall t.val) := by
  intro i a b c p u v
  change G.vertices.Join i a b c at p
  change G.Arrow y a at u
  change G.Arrow y b at v
  change Joins 4 k i.val K (send a.wall u.val) (send b.wall v.val)
    (send c.wall (G.multiply p u v).val)
  cases p with
  | low f =>
    rw [(G.graph _ _ _).1 f]
    exact h f _ _
  | top e a b c =>
    erw [(G.graph (.top e a b c) u v).2 e rfl rfl,e]
    exact step _ _ _ _ (Triangle.of_product (x := y) (G.spine_at _)
      (u.property.2.trans v.property.1.symm))

theorem traces_start (K : SetPre (theta 4)) (h : StrictSegal (Support.thetaSystem 4) K) (k : Nat) :
    Traces (k := k) (K := K) (start K h) (disk 4 k) (fun _ t => t) :=
  fun ⦃_ _ _ _⦄ p => False.elim p

end
end WeakUnits.Cells.Family
