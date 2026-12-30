module
public import WeakUnits.SingleThetaSection
public import WeakUnits.WreathRealization
public import WeakUnits.LabelPathObject
public import WeakUnits.LocalizedPathEndpoints

@[expose] public section

/-! # Path objects stay among the complete truncated theta models -/
namespace WeakUnits.Theta.Direct.Local
open Site Positive
open Ordinary (Relative)
noncomputable section
variable {n : Nat} {X Y Z : (spaces n).Obj}

open LabelPath (paths endAt)

def path (Y : (spaces n).Obj) : (spaces n).Obj :=
  ⟨paths Y.val,Parameters.cotensor (modelTheory n) Y.property _⟩

def ev (Y : (spaces n).Obj) (e : Fin 2) : (spaces n).Hom (path Y) Y := endAt Y.val e

theorem path_of {p q : (spaces n).Hom X Y} (h : Related p q) :
    ∃ z : (spaces n).Hom X (path Y),
      (spaces n).mul z (ev Y 0) = p ∧ (spaces n).mul z (ev Y 1) = q := by
  let i : Fun (theta n) (theta n) := ⟨id,fun f => f,fun _ => rfl,fun _ _ => rfl⟩
  have k : InjectiveFibrant Y.val := Direct.injective Y.property
  exact (LabelPath.lift (i := i) (T := Y.val) (Y := X.val) (a := p) (b := q) k k h).2

theorem ends (Y : (spaces n).Obj) :
    (spaces n).embed.map (ev Y 0) = (spaces n).embed.map (ev Y 1) := by
  obtain ⟨s,l,r⟩ := path_of (X := Y) (Y := Y) (Related.refl ((spaces n).one Y))
  exact Relative.same_projection (C := spaces n) _ _ s
    ((weak_iff _).mpr (LabelPath.weak (Direct.injective Y.property) 0)) l r

theorem same {p q : (spaces n).Hom X Y} (h : Related p q) :
    (spaces n).embed.map p = (spaces n).embed.map q := by
  obtain ⟨z,rfl,rfl⟩ := path_of (X := X) (Y := Y) h
  exact ((spaces n).embed.mul _ _).trans
    ((congrArg (fun t => (spaces n).loc.mul ((spaces n).embed.map z) t) (ends Y)).trans
     ((spaces n).embed.mul _ _).symm)

end
end WeakUnits.Theta.Direct.Local
