module
public import WeakUnits.FixedFibration
public import WeakUnits.CoreComponents
public import WeakUnits.GlobeHeight

@[expose] public section

/-! # The lower skeleton survives the assigned-boundary construction -/
namespace WeakUnits.Theta
open Site
open Pasting (TrivialFibration)
variable {C : Cat} {S : Support C} {d : Height S}
    {X Y : Pre C} {K L : SetPre C} {x : C.Obj}

noncomputable def Site.SetIso.ofBijective (f : NatMap K L)
    (one : ∀ x, Function.Injective (@f.app x))
    (onto : ∀ x (s : L.obj x), ∃ t, f.app t = s) : SetIso K L where
  to := f
  inv :=
    { app := fun s => (onto _ s).choose
      natural := fun g s => one _ (by
        rw [f.natural,(onto _ _).choose_spec,(onto _ _).choose_spec]) }
  left t := one _ (onto _ _).choose_spec
  right t := (onto _ t).choose_spec

namespace Height
variable (d : Height S)

noncomputable def lift (a : Transform Y X) : Transform Y (d.fixed a) :=
  pullback.lift _ _ a (d.unit Y) (d.unit_natural a).symm

theorem unit_bij (Y : Pre C) (l : d.low x) (n : Nat) :
    Function.Injective (@((d.unit Y).val x).app n) ∧
      ∀ t : ((d.right Y).obj x).obj n, ∃ s, ((d.unit Y).val x).app s = t :=
  d.unit_bijective (Y.level n) l

theorem skeleton_one (a : Transform Y X) (l : d.low x) (n) :
    Function.Injective (@((d.skeleton a).val x).app n) := by
  intro p q e
  apply Pair.ext _ e
  exact (d.unit_bij X l n).1 ((Pair.agree p).trans
    ((congrArg ((d.map a).val x).app e).trans (Pair.agree q).symm))

theorem lift_onto (a : Transform Y X) (l : d.low x) (n) (p : ((d.fixed a).obj x).obj n) :
    ∃ t, ((d.lift a).val x).app t = p := by
  obtain ⟨t,h⟩ := (d.unit_bij Y l n).2 (Pair.right p)
  exact ⟨t,d.skeleton_one a l n h⟩

theorem lift_one (a : Transform Y X) (l : d.low x) (n) :
    Function.Injective (@((d.lift a).val x).app n) :=
  fun {_ _} e => (d.unit_bij Y l n).1 (congrArg Pair.right e)

theorem low_projection (a : Transform K.const X) (l : d.low x) :
    TrivialFibration ((d.skeleton a).val x) :=
  TrivialFibration.of_bijective (d.skeleton_one a l) (fun n p => by
    obtain ⟨t,rfl⟩ := (d.unit_bij K.const l n).2 p
    exact ⟨((d.lift a).val x).app t,rfl⟩)

theorem low_truncated (a : Transform K.const X) (l : d.low x) :
    Pasting.Truncated ((d.fixed a).obj x) :=
  TrivialFibration.truncated (D := Label (d.sk x) K) (p := (d.skeleton a).val x)
    (d.low_projection a l)

theorem low_inj (a : Transform K.const X) (l : d.low x) (n) :
    Function.Injective (@((d.fixed a).toPi.val x).app n) := by
  intro p q e
  let f : Pasting.Map ((d.fixed a).obj x) (Pasting.discrete (Label (d.sk x) K)) :=
    (d.skeleton a).val x
  exact d.skeleton_one a l n ((f.descend_eq p).symm.trans
    ((congrArg f.descend e).trans (f.descend_eq q)))

noncomputable def lower (a : Transform K.const X) : NatMap K (d.fixed a).pi where
  app u := ((d.fixed a).toPi.val _).app (((d.lift a).val _).app (m := 0) u)
  natural f t := ((d.lift a).thenMap (d.fixed a).toPi).natural f (n := 0) t

theorem lower_bij (a : Transform K.const X) (l : d.low x) :
    Function.Injective (@(d.lower a).app x) ∧
      ∀ s : (d.fixed a).pi.obj x, ∃ t, (d.lower a).app t = s := by
  refine ⟨fun {_ _} e => d.lift_one a l 0 (d.low_inj a l 0 e),?_⟩
  intro s
  obtain ⟨p,rfl⟩ := ((d.fixed a).obj x).quotient_onto 0 s
  obtain ⟨t,rfl⟩ := d.lift_onto a l 0 p
  exact ⟨t,rfl⟩

end Height

variable {n : Nat} {N : SetPre (theta n)} {T : Pre (theta (n+1))}

noncomputable def assignedLower (a : Transform N.const (T.pull (Reduction.top n).i)) :
    SetIso N ((assigned a).pi.pull (Reduction.top n).i) := by
  let H := Reduction.top n
  let d := height (n+1)
  let p : Transform (N.pull H.r).const T := H.extend a
  exact (Reduction.restricted (Reduction.inclusion n) N).trans (SetIso.ofBijective
    ((d.lower p).pull H.i) (fun x => (d.lower_bij p (Reduction.low_obj n x)).1)
    (fun x => (d.lower_bij p (Reduction.low_obj n x)).2))

end WeakUnits.Theta
