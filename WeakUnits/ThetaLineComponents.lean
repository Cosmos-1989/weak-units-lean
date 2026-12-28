module
public import WeakUnits.ThetaLineSegal
public import WeakUnits.WalkingRecognition
public import WeakUnits.UnitEndpoints
public import WeakUnits.SaturationEquivalence

@[expose] public section

/-! # Identity components agree before and after the universe change -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (Theta.wreath (theta 0))}

open Theta.Support (thetaSystem)
open Theta.Positive.Outer (one dom arr ob tri dom_one)
open TupleFrame (enlarge leave)
open Pasting.Degeneracy (inject)

abbrev high (S : Pre (Theta.wreath (theta 0))) := enlarge (read S)

def down (S : Pre (Theta.wreath (theta 0))) (m : Nat) :
    Hom (layer (high S) m) (asSpace (S.obj (line m))) where
  app x := x.down
  nat _ s x := congrArg ((S.obj (line m)).act (ordinal s)) (S.ident x.down)

def up (S : Pre (Theta.wreath (theta 0))) (m : Nat) :
    Hom (asSpace (S.obj (line m))) (layer (high S) m) where
  app x := ⟨x⟩
  nat _ s x := congrArg ULift.up
    (congrArg ((S.obj (line m)).act (ordinal s)) (S.ident x)).symm

theorem cls_iff {x y : (arr S).obj 0} :
    cls (high S) (p := MG.edge) ⟨x⟩ = cls (high S) (p := MG.edge) ⟨y⟩ ↔ (arr S).cls x = (arr S).cls y :=
  ⟨fun h => congrArg (pcMap (down S 1) ()) h,
    fun h => congrArg (pcMap (up S 1) ()) h⟩

theorem id_eq (x : (ob S).obj 0) :
    MG.identity (high S) ⟨x⟩ = ⟨(one S).app x⟩ :=
  congrArg ULift.up ((arr S).ident _)

theorem weak_iff {x : (arr S).obj 0} :
    MG.Weak (high S) ⟨x⟩ ↔ (one S).saturation.has x := by
  rw [Pasting.ComponentsOf.image_zero]
  constructor
  · rintro ⟨⟨y⟩,e⟩
    exact ⟨y,(cls_iff (S := S)).mp
      ((congrArg (cls (high S)) (id_eq (S := S) y).symm).trans e.symm)⟩
  rintro ⟨y,e⟩
  exact ⟨⟨y⟩,((cls_iff (S := S)).mpr e.symm).trans
    (congrArg (cls (high S)) (id_eq (S := S) y).symm)⟩

theorem units_iff (x : (arr S).obj k) :
    (MG.units (high S)).has (p := ()) (k := k) ⟨x⟩ ↔ (one S).saturation.has x := by
  have e : atVertex (high S) (p := MG.edge) (k := k) 0 ⟨x⟩ =
      ⟨(arr S).act (Arrow.pick 0) x⟩ :=
    congrArg ULift.up (congrArg ((arr S).act (Arrow.pick 0)) (S.ident x))
  change MG.Weak (high S) _ ↔ _
  rw [e,weak_iff]
  exact ⟨(one S).reflects _,fun h => (one S).saturation.stable _ h⟩

end Line

end
end WeakUnits.Rezk.Kan.Basis
