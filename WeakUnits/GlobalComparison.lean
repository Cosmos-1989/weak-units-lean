module
public import WeakUnits.GridPresentationIdentity

@[expose] public section

/-! # Global natural zigzags with detection of weak equivalences -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
namespace Grid
open Rect.Multi (truncated model)
open Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets tuples_iff)
open Ordinary (Relative)
variable {C D E : Relative.{1,0}}

/-- Both zigzags are defined on the entire relative categories, with
every intermediate stage a relative functor. -/
structure Global (F : RelFun C D) (G : RelFun D C) : Prop where
  detects : DetectsWeak F
  reflects : DetectsWeak G
  unit : Zigzag (.identity C) (F.follow G)
  counit : Zigzag (.identity D) (G.follow F)

namespace Global
variable {F : RelFun C D} {G : RelFun D C} {U : RelFun D E} {V : RelFun E D}

theorem swap (a : Global F G) : Global G F :=
  ⟨a.reflects,a.detects,a.counit,a.unit⟩

theorem diagrams (a : Global F G) : DiagramInverses F G :=
  ⟨fun _ t => a.unit.pre t,a.counit⟩

theorem thenPair (a : Global F G) (b : Global U V) :
    Global (F.follow U) (V.follow G) :=
  ⟨fun f => (b.detects _).trans (a.detects f),
    fun f => (a.reflects _).trans (b.reflects f),
    a.unit.join ((b.unit.pre F).post G),b.counit.join ((a.counit.pre V).post U)⟩

theorem by_identity (a : F.follow G = .identity _) (b : G.follow F = .identity _) :
    Global F G := by
  have d {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
      (k : F.follow G = .identity _) : DetectsWeak F := by
    intro X Y f
    refine ⟨fun h => ?_,F.weak f⟩
    have r : C.weak ((F.follow G).map f) := G.weak _ h
    rw [k] at r
    exact r
  exact ⟨d a,d b,by rw [a]; exact .refl _,by rw [b]; exact .refl _⟩

end Global

theorem unfold_global (n : Nat) : Global (unpack n) (pack n) :=
  Global.by_identity rfl rfl

theorem grid_global (n : Nat) : Global (readGrid n) (writeGrid n) :=
  Global.by_identity rfl rfl

theorem sets_global (n : Nat) : Global (readSets n) (writeSets n) :=
  Global.by_identity rfl rfl

end Grid
end
end WeakUnits.Theta.Direct
