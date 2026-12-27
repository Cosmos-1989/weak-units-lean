module
public import WeakUnits.SegalInnerHorns

@[expose] public section

/-! # A homotopy in a fibrant target is represented by one cylinder and one walking isomorphism -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}

theorem Homotopic.single {A : Space.{u} n} {B : Space.{1} n} {f g : Hom A B}
    (e : Homotopic f g) (d : Fibrant B) :
    ∃ w : Hom (cylinder A) B, evaluate w 0 = f ∧ evaluate w 1 = g := by
  obtain ⟨w,l,r,_⟩ :=
    centred (s := name g) (f := endMap (MapSpace A B)) rfl (d.mapSpace A) (name f) e.names
  exact ⟨valuePath w,congrArg value l,congrArg value r⟩

theorem Homotopic.walking {X Y : Space.{1} 1} {f g : Hom X Y}
    (e : Homotopic f g) (d : Fibrant Y) :
    ∃ w : Hom (prod CSS.walking X) Y,
      (MG.WalkingPath.atBit X 0).comp w = f ∧ (MG.WalkingPath.atBit X 1).comp w = g := by
  obtain ⟨h,l,r⟩ := e.single d
  obtain ⟨w,t⟩ := MG.WalkingPath.extend d h
  exact ⟨w,(t 0).trans l,(t 1).trans r⟩

end
end WeakUnits.Rezk.Kan
