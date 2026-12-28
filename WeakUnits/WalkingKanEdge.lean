module
public import WeakUnits.SmallVerticalKan

@[expose] public section

/-! # Extending any Kan edge to the groupoid interval by an explicit contraction -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section
variable {m n k l : Nat} {L K M : Simp} {X Y : Space.{0} 0}

namespace Bits
open Pasting.Cylinder (const meet meet_zero meet_one)
open Theta.DiscreteTarget (bare point)

def nerve : Simp where
  obj n := Fin (n+1) → Fin 2
  act f x := fun i => x ((Coordinates.simplex f).app i)
  ident _ := rfl
  comp _ _ _ := rfl

def edge : Map (Pasting.simplex 1) nerve :=
  ⟨fun t => (Coordinates.simplex t).app,fun _ _ => rfl⟩

def base : Map nerve (Pasting.simplex 1) :=
  ⟨fun _ => const 0 _,fun _ _ => rfl⟩

theorem mono (n : Nat) : Function.Injective (@edge.app n) := by
  intro f g e
  exact Arrow.ext fun i h => congrArg Fin.val (congrFun e ⟨i,Nat.lt_succ_of_le h⟩)

theorem equiv : HEquiv edge :=
  ⟨base,.step ⟨meet,fun _ _ _ => rfl,meet_zero,meet_one⟩,
    .step ⟨fun x t i => if (Coordinates.simplex t).app i = 0 then 0 else x i,
      fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩

theorem extend (k : KanObject K) (x : K.obj 1) :
    ∃ a : Map nerve K, a.app (m := 1) id = x := by
  let f : Map (Pasting.simplex 1) K := ⟨fun t => K.act t x,fun u t => (K.comp u t x).symm⟩
  obtain ⟨s⟩ := TrivialFibration.contracts (Pasting.Functions.weak_inclusion k mono equiv)
  let a := bare (s.sectionMap.app (point f))
  have r : edge.thenMap a = f := congrArg bare (s.right (point f))
  exact ⟨a,(congrArg (fun t : Map (Pasting.simplex 1) K => t.app (Arrow.ident 1)) r).trans
    (K.ident x)⟩

end Bits

end
end WeakUnits.Rezk.Kan.Basis
