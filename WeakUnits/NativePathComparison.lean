module
public import WeakUnits.WalkNerveIso
public import WeakUnits.ExcisionSolutions

@[expose] public section

/-! # Relative comparison in the first free layer by transport of the walk theorem -/
namespace WeakUnits.Cells.Plane.PathCode
open Native Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Native.FreeSource Native.Diagram Rewriting Rewriting.Incidence
noncomputable section
variable {O : Type} {E : (objects O).Ends → Type} {X Y : Shape (theta 0)}

open Theta.Attachment
namespace Relabel
variable {C : Cat} {P Q : SetPre C} {A : Part P} {B : Part Q} {Z : Pre C}
    (f : SetIso P Q) (c : f.Takes A B)

def pair : PairMap B A := ⟨f.inv,fun t => (c.reverse t).mp⟩

theorem excision : (pair f c).Excision := by
  refine ⟨fun t => (c.reverse t).mpr,fun t _ => ⟨f.to.app t,f.left t⟩,?_⟩
  intro x t s _ _ e
  exact (f.right t).symm.trans ((congrArg f.to.app e).trans (f.right s))

include c in
theorem transfer (e : Fin 2 → (space (full P) Z).obj 0)
    (h : ∀ v, PathRestriction.All (select Z (top B)) v) :
    PathRestriction.All (select Z (top A)) e := by
  intro g d
  exact (excision f c).paths e g d (h _ _ ((pair f c).match_ends e g d))

end Relabel

theorem native_paths {Z : Pre (siteCat 1)} (k : SegalFibrant (system 1) Z)
    (e : Fin 2 → (space (full (source E)) Z).obj 0) :
    PathRestriction.All (select Z (top (letters₁ E).core)) e :=
  Relabel.transfer _ (takes_core E) e (Pure.on_all (graphOf E) k)

end
end WeakUnits.Cells.Plane.PathCode
