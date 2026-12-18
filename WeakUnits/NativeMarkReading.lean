module
public import WeakUnits.LayerCharacterization
public import WeakUnits.NativeBeadReading

@[expose] public section

/-! # Reading the strict identity markings over their nested boundaries -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace FourNerve
variable {U V L : Four.{0}} (u : StrictMap U V) (v : StrictMap V L)

open Labels (FamilyOf down Correct Related)
open Labels.Arrays (LayerTest)
open Rect.Prolong.Tables (ProductCompatible)

open Native.String (point bead readBead peel)
open Labels.Arrays (UnitMarking IsIdentity Closed)
open Labels (atoms ClassOf)
open Disks (globes)

theorem marks₀ (U : Four.{0}) (a)
    (t : String (first U) a (susp (theta 3).pt)) :
    (D₀ U a).has (0 : Fin 4) t ↔
      ∃ x : (objects U.O).X a, ∃ v : Cells.Hom U.one x x, Acts U.one 0 rfl U.rel1 v ∧
        bead (N := first U) (x := (theta 3).pt) (point (second U) v) = t := by
  constructor
  · rintro ⟨b,x,v,q,h⟩
    cases a; cases b
    exact ⟨x,v,q,h⟩
  rintro ⟨x,v,q,rfl⟩
  exact ⟨a,x,v,q,rfl⟩

theorem marks₁ (U : Four.{0}) (a)
    (t : String (second U) a (susp (theta 2).pt)) :
    (D₁ U a).has (0 : Fin 3) t ↔
      ∃ x : (U.one).X a, ∃ v : Cells.Hom U.two x x, Acts U.two 1 rfl U.rel2 v ∧
        bead (N := second U) (x := (theta 2).pt) (point (third U) v) = t := by
  constructor
  · rintro ⟨b,x,v,q,h⟩
    have l := congrArg (String.readBead (first U) ((globes 3).upper (0 : Fin 3))) h
    change (Sigma.mk b (bead (N := second U) (x := (theta 2).pt) (point (third U) v)) :
      Σ j, String (second U) j (susp (theta 2).pt)) = Sigma.mk a t at l
    obtain ⟨⟩ := l
    exact ⟨x,v,q,rfl⟩
  rintro ⟨x,v,q,rfl⟩
  exact ⟨a,x,v,q,rfl⟩

theorem marks₂ (U : Four.{0}) (a)
    (t : String (third U) a (susp (theta 1).pt)) :
    (D₂ U a).has (0 : Fin 2) t ↔
      ∃ x : (U.two).X a, ∃ v : Cells.Hom U.three x x, Acts U.three 2 rfl U.rel3 v ∧
        bead (N := third U) (x := (theta 1).pt) (point (last U) v) = t := by
  constructor
  · rintro ⟨b,x,v,q,h⟩
    have l := congrArg (String.readBead (first U) ((globes 3).upper (1 : Fin 3))) h
    have l := congrArg (String.peel (second U) ((globes 2).upper (0 : Fin 2))) l
    change (Sigma.mk b (bead (N := third U) (x := (theta 1).pt) (point (last U) v)) :
      Σ j, String (third U) j (susp (theta 1).pt)) = Sigma.mk a t at l
    obtain ⟨⟩ := l
    exact ⟨x,v,q,rfl⟩
  rintro ⟨x,v,q,rfl⟩
  exact ⟨a,x,v,q,rfl⟩

theorem marks₃ (U : Four.{0}) (a)
    (t : String (last U) a (susp (theta 0).pt)) :
    (D₃ U a).has (0 : Fin 1) t ↔
      ∃ x : (U.three).X a, ∃ v : Cells.Hom U.four x x, Acts U.four 3 rfl U.equal4 v ∧
        bead (N := last U) (x := (theta 0).pt) v = t := by
  constructor
  · rintro ⟨b,x,v,q,h⟩
    have l := congrArg (String.readBead (first U) ((globes 3).upper (2 : Fin 3))) h
    have l := congrArg (String.peel (second U) ((globes 2).upper (1 : Fin 2))) l
    have l := congrArg (String.peel (third U) ((globes 1).upper (0 : Fin 1))) l
    change (Sigma.mk b (bead (N := last U) (x := (theta 0).pt) v) :
      Σ j, String (last U) j (susp (theta 0).pt)) = Sigma.mk a t at l
    obtain ⟨⟩ := l
    exact ⟨x,v,q,rfl⟩
  rintro ⟨x,v,q,rfl⟩
  exact ⟨a,x,v,q,rfl⟩

end FourNerve
end Native
end
end WeakUnits.Cells
