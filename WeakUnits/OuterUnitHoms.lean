module
public import WeakUnits.OuterReindexing
public import WeakUnits.TamNamedHoms

@[expose] public section

/-! # The unit on rectangular diagrams is fully faithful and meets every object component -/

namespace WeakUnits.Theta
open Site
open Pasting (Arrow Simp Map simplex KanObject HEquiv SimpIso)
variable {C : Cat} {X Y Z : Pre C} {n m k : Nat}
namespace Positive
open Strings Collapse.Wreath

namespace Rect
noncomputable section
namespace Multi
open Prolong (lattice rowAt rowMap Segal row_injective)
open Prolong.Full (rows Layer Regular AxisComplete sample sampleModel recover)
open Prolong.Full.InnerIndex (descend rise lane laneMap)
open Row (fibrantModel replace replace_equiv replace_fibrant replace_iff fibrantMap)
open Outer (CompleteSegal)
variable {U V W : Pre (product n)} {R S T : Pre (product (n+1))}

namespace OuterStep
open SmallObject (Pushout Mono)

open Tuple (atObject designate names compareHom induced send compare_equiv)
open Outer (ob)
open Outer.DK (onHom Essential FullyFaithful sends)
open Tamsamani.Coordinates (induced_iff pushed pushed_val pushed_iff)

variable {A B : Pre (theta (n+1))} (a : Transform A B)
    (u : Transform (multi A) R) (v : Transform (multi B) S)
    (f : Transform R S)
    (sq : (a.pull (rho (n+1)).toFun).thenMap v = u.thenMap f)

include sq in
theorem nodes (x : (ob A).obj 0) :
    designate (rho n) (X := B) (T := S) v (sends a x) =
      (f.val (0,(product n).pt)).app (designate (rho n) (X := A) (T := R) u x) :=
  (congrArg (v.val (0,(product n).pt)).app
    (a.natural ((theta (n+1)).last _) x).symm).trans
    (SmallObject.apply_eq sq _)

include sq in
theorem hits (w : ∀ t, HEquiv (v.val t)) (h : Essential (C := theta n) a) : Onto f := by
  intro y
  obtain ⟨b,e⟩ := (Tuple.object_equiv (rho n) (X := B) (T := S) v w (product n).pt).onto y
  obtain ⟨x,r⟩ := h b
  exact ⟨_,(congrArg (objects S).cls (nodes a u v f sq x).symm).trans
    ((congrArg (atObject (rho n) (X := B) (T := S) v (product n).pt).components r).trans e)⟩

include sq in
theorem at_labels (k : InjectiveFibrant A) (l : InjectiveFibrant B)
    (r : InjectiveFibrant R) (s : InjectiveFibrant S)
    (w : ∀ t, HEquiv (u.val t)) (d : ∀ t, HEquiv (v.val t))
    (h : Outer.DK.FullyFaithful (C := theta n) a) (x y : (ob A).obj 0) (t) :
    HEquiv ((induced f (names (rho n) (X := A) (T := R) u x y)).val t) := by
  let p := names (rho n) (X := A) (T := R) u x y
  let q := names (rho n) (X := B) (T := S) v (sends a x) (sends a y)
  have e : q = send f p :=
    funext (Tuple.two (P := fun i => q i = send f p i) (nodes a u v f sq x) (nodes a u v f sq y))
  let b := compareHom (rho n) (X := A) (T := R) u x y
  let c := compareHom (rho n) (X := B) (T := S) v (sends a x) (sends a y)
  apply (pushed_iff f p q e t).mp
  apply HEquiv.cancel_left (compare_equiv (rho n) u x y k r w t)
  have eq : (b.val t).thenMap ((pushed f p q e).val t) =
      ((onHom (C := theta n) a x y).val ((rho n).obj t)).thenMap (c.val t) :=
    Map.ext fun z => Subtype.ext ((pushed_val f p q e t ((b.val t).app z)).trans
      (congrArg (fun r => (Transform.val r (1,t)).app z.val) sq).symm)
  exact (congrArg HEquiv eq).mpr ((h x y _).comp
    (compare_equiv (rho n) v _ _ l s d t))

include sq in
theorem faithful (k : InjectiveFibrant A) (l : InjectiveFibrant B)
    (r : InjectiveFibrant R) (s : InjectiveFibrant S)
    (w : ∀ t, HEquiv (u.val t)) (d : ∀ t, HEquiv (v.val t))
    (h : Outer.DK.FullyFaithful (C := theta n) a) : OnHoms f := by
  intro z t
  obtain ⟨x,hx⟩ := (Tuple.object_equiv (rho n) (X := A) (T := R) u w (product n).pt).onto (z 0)
  obtain ⟨y,hy⟩ := (Tuple.object_equiv (rho n) (X := A) (T := R) u w (product n).pt).onto (z 1)
  let p := names (rho n) (X := A) (T := R) u x y
  exact (induced_iff f r s (a := p) (b := z) (Tuple.two hx hy) t).mp
    (at_labels a u v f sq k l r s w d h x y t)

theorem unit_onto (h : InnerClosed R) : Onto (η R) :=
  hits _ _ _ _ (triangle R) (from_equiv h) (test h).1

theorem unit_homs (h : InnerClosed R) : OnHoms (η R) :=
  faithful _ _ _ _ (triangle R) (fibrant h).injective
    (Realization.Completion.complete _).fibrant.injective h.injective (fold h).injective
    (comparison_equiv h) (from_equiv h) (test h).2

end OuterStep
end Multi
end
end Rect
end Positive
end WeakUnits.Theta
