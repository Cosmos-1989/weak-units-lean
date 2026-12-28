module
public import WeakUnits.ThetaLineComponents

@[expose] public section

/-! # The source projection of identity components is the first Θ completeness test -/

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

open Pasting.Degeneracy (test_iff)

abbrev unitSpace (S : Pre (Theta.wreath (theta 0))) :=
  asSpace (one S).saturation.toSimp

def lower (S : Pre (Theta.wreath (theta 0))) :
    Hom (MG.units (high S)).obj (unitSpace S) where
  app x := ⟨x.val.down,(units_iff (S := S) x.val.down).mp x.property⟩
  nat b s x := Subtype.ext ((down S 1).nat b s x.val)

def raise (S : Pre (Theta.wreath (theta 0))) :
    Hom (unitSpace S) (MG.units (high S)).obj where
  app x := ⟨⟨x.val⟩,(units_iff (S := S) x.val).mpr x.property⟩
  nat b s x := Subtype.ext ((up S 1).nat b s x.val)

abbrev projection (S : Pre (Theta.wreath (theta 0))) :=
  asHom (Pasting.Degeneracy.project (one S) (dom S))

theorem square (S : Pre (Theta.wreath (theta 0))) :
    (MG.source (high S)).comp (down S 0) = (lower S).comp (projection S) :=
  Hom.ext fun x => (ob S).ident ((dom S).app x.val.down)

theorem square' (S : Pre (Theta.wreath (theta 0))) :
    (projection S).comp (up S 0) = (raise S).comp (MG.source (high S)) :=
  Hom.ext fun x => congrArg ULift.up ((ob S).ident ((dom S).app x.val)).symm

theorem saturated_iff (d : Theta.SegalFibrant support S) :
    MG.Saturated (high S) ↔
      Vertical.Anodyne (Pasting.inside (one S).range (one S).saturation) := by
  refine Iff.trans ?_ (test_iff (r := dom S) dom_one
    (Theta.Positive.Outer.UnitPaths.source_kan (S := thetaSystem 0) d)).symm
  constructor
  · intro h
    have v : Trivial (projection S) := retract_trivial (raise S) (up S 0)
      (lower S) (down S 0) (square' S).symm (square S).symm rfl rfl h
    intro K U V u
    exact trivial_map v u
  intro h
  exact retract_trivial (lower S) (down S 0) (raise S) (up S 0)
    (square S).symm (square' S).symm rfl rfl (trivial_hom h)

theorem spinal (d : Theta.SegalFibrant support S) : MG.Spinal (high S) :=
  ⟨up_fibrant (segal_of d).1,fun m =>
    retract_restriction (leave _) (TupleFrame.enter _) rfl _ ((segal_of d).2 m)⟩

end Line

end
end WeakUnits.Rezk.Kan.Basis
