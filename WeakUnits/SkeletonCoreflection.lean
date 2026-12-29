module
public import WeakUnits.StrictNerveRecognition
public import WeakUnits.LowerSubstitution

@[expose] public section

/-! # A coreflection onto nerves with only identity cells at the top level -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace DimensionChange
variable {C D : Cat} {K L M : SetPre C} {A : SetPre D}

def BijAt (p : NatMap K L) (u : C.Obj) : Prop :=
  Function.Injective (@p.app u) ∧ ∀ a : L.obj u, ∃ b, p.app b = a

theorem BijAt.iso (e : SetIso K L) (u : C.Obj) : BijAt e.to u :=
  ⟨fun {a b} w => (e.left a).symm.trans ((congrArg e.inv.app w).trans (e.left b)),
    fun s => ⟨_,e.right s⟩⟩

theorem BijAt.seq {p : NatMap K L} {q : NatMap L M} {u : C.Obj}
    (i : BijAt p u) (j : BijAt q u) : BijAt (p.seq q) u := by
  refine ⟨fun {_ _} e => i.1 (j.1 e),?_⟩
  intro s
  obtain ⟨t,rfl⟩ := j.2 s
  obtain ⟨a,rfl⟩ := i.2 t
  exact ⟨a,rfl⟩

variable (H : Reduction C D)

def projection (M : SetPre C) : NatMap ((M.pull H.i).pull H.r) M where
  app := fun {u} s => M.res (H.projection u) s
  natural := fun f s => ((M.comp _ _ s).trans
    (congrArg (fun g => M.res g s) (H.projection_natural f).symm)).trans (M.comp _ _ s).symm

variable {H} (h : FullyFaithful H.i)

include h in
theorem bijective (M : SetPre C) (u : D.Obj) :
    BijAt (projection H M) (H.i.obj u) := by
  have e : @(projection H M).app (H.i.obj u) =
      @(Reduction.restricted h (M.pull H.i)).inv.app u := by
    funext s
    exact congrArg (fun g => M.res g s) (Reduction.lift_inverse h u).symm
  unfold BijAt
  rw [e]
  exact BijAt.iso (Reduction.restricted h (M.pull H.i)).symm u

def lift (p : NatMap (A.pull H.r) M) :
    NatMap (A.pull H.r) ((M.pull H.i).pull H.r) :=
  (H.lowerLabel (A := full A) p.label).flatten.pull H.r

theorem factor (p : NatMap (A.pull H.r) M) :
    (lift p).seq (projection H M) = p :=
  NatMap.ext fun a => Label.at_eq (H.upper_lower (A := full A) p.label) a trivial

include h in
theorem detect {p q : NatMap (A.pull H.r) ((M.pull H.i).pull H.r)}
    (e : p.seq (projection H M) = q.seq (projection H M)) : p = q := by
  have r : p.pull H.i = q.pull H.i := NatMap.ext fun {u} s =>
    (bijective h M u).1 (congrArg (fun t : NatMap (A.pull H.r) M => t.app s) e)
  have k : Reduction.descend h p = Reduction.descend h q := by
    unfold Reduction.descend
    rw [r]
  exact (Reduction.pull_descend h p).symm.trans
    ((congrArg (fun f => NatMap.pull f H.r) k).trans (Reduction.pull_descend h q))

end DimensionChange
end
end WeakUnits.StrictTower
