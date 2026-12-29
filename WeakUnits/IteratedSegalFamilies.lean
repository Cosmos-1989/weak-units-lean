module
public import WeakUnits.AxisOverAConstant
public import WeakUnits.CategoryOnTuples

@[expose] public section

/-! # Iterated complete Segal objects are closed under families over a Kan space -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Simp Map KanObject KanFibration Arrow HEquiv SimpIso)
open Entire (represented)
open Entire.Saturation (rep)
noncomputable section
namespace OverConstant
variable {C : Cat} {W X Y : Pre C} {S K L : Simp} {x y : C.Obj} {n m : Nat}
open Normalize (constant)

open Multi (Fold)
open Prolong.Full (axis_transport)
open Prolong.Full.InnerIndex (lane laneMap)

theorem fold_of_fibres {X Y : Pre (product n)} (p : Family X S)
    (k : KanObject S) (u : Transform X Y) (w : Theory.Pointwise u)
    (l : InjectiveFibrant Y) (h : ∀ s, Fold n (p.fibre s)) : Fold n Y := by
  induction n with
  | zero => exact l
  | succ n ih =>
    have a := Outer.regular p k u w l (fun s => (h s).1)
    refine ⟨a,(axis_transport u w).mp ((Outer.complete_iff p k).mpr (fun s => (h s).2.1)),?_⟩
    intro m
    exact ih (Outer.row p m) (laneMap u m) (fun x => w (m,x))
      (Prolong.row_injective a.fibrant m) (fun s => (h s).row m)

theorem split_fibrant {T : Pre (delta C)} (l : InjectiveFibrant T) (z : Tuple.Points T n) :
    InjectiveFibrant ((SplitRow.family l n).fibre z) := by
  intro A B i m v a
  obtain ⟨g,e⟩ := Tuple.injective l z i m v (a.thenMap (Split.out l z))
  exact ⟨g.thenMap (Split.back l z),(congrArg (fun f => Transform.thenMap f (Split.back l z)) e).trans
    (congrArg a.thenMap (Split.out_back l z))⟩

theorem split_models {T : Pre (delta C)} {R : Pre C → Prop} (Q : Theory R)
    (l : InjectiveFibrant T) (z : Tuple.Points T n) (h : R (Tuple.fibre T z)) :
    R ((SplitRow.family l n).fibre z) :=
  (Q.invariant (Split.out l z) (split_fibrant l z) (Tuple.injective l z)
    (fun x => HEquiv.of_iso (Split.identify l z x))).mpr h

theorem row_from_tuples {T : Pre (delta (product n))} (d : Reduced T)
    (m : Nat) (h : ∀ z : Tuple.Points T m, Fold n (Tuple.fibre T z)) :
    Fold n (lane T m) := by
  have k : KanObject (Power (Split.centre T) m) :=
    power_kan (Split.family d.fibrant).parameter m
  exact fold_of_fibres (SplitRow.family d.fibrant m) k (laneMap (Split.forget T) m)
    (fun x => Split.pointwise d.fibrant d.zero (m,x))
    (Prolong.row_injective ((Prolong.Full.forms (product n)).restrict_fibrant d.fibrant) m)
    (fun z => Mixed.last.mp (split_models (Mixed.Presentation.theory 0 n)
      d.fibrant z (Mixed.last.mpr (h z))))

end OverConstant
end
end WeakUnits.Theta.Positive.Rect.Algebra
