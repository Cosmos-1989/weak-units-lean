module
public import WeakUnits.RightDiagram
public import WeakUnits.EnrichedYoneda

@[expose] public section

/-! # Enriched right Kan extension for diagrams on full sites -/

namespace WeakUnits.Theta
open Site
open Pasting (Simp Map SimpIso Arrow TrivialFibration KanObject HEquiv)
variable {C D : Cat} {X Y Z : Pre C} {T : Pre D}
namespace Positive
noncomputable section
open SmallObject
variable {W : Wide C} {V : Wide D} {F : Index V W}

namespace Index
variable (F : Index V W) (X : Pre C) (T : Pre D)

def evaluateFamily : Map (X.maps (F.rightObj T)) ((X.pull F.toFun).maps T) where
  app q := (q.pull F.toFun).thenMap (F.eval T)
  natural _ _ := rfl

def liftFamily : Map ((X.pull F.toFun).maps T) (X.maps (F.rightObj T)) where
  app {n} q := fullLift (F := F) (X := X.tensor (Pasting.simplex n)) q
  natural := by
    intro m n u q
    apply full_unique
    refine (full_lift (X := X.tensor (Pasting.simplex m)) (F := F) _).trans ?_
    exact (congrArg (fun j => ((X.vary (simplexMap u)).pull F.toFun).thenMap j)
      (full_lift (X := X.tensor (Pasting.simplex n)) (F := F) q)).symm

def mappingIso : SimpIso (X.maps (F.rightObj T)) ((X.pull F.toFun).maps T) where
  to := evaluateFamily F X T
  inv := liftFamily F X T
  left _ := full_unique (full_lift (X := X.tensor _) (F := F) _)
  right q := full_lift (X := X.tensor _) (F := F) q

variable {X T}
theorem pulled (a : Transform X Y) (k : TrivialFibration (a.into (F.rightObj T))) :
    TrivialFibration ((a.pull F.toFun).into T) := by
  have e : ((a.pull F.toFun).into T) =
      (((mappingIso F Y T).inv.thenMap (a.into (F.rightObj T))).thenMap
        (mappingIso F X T).to) :=
    Pasting.Map.ext fun q => (congrArg ((a.pull F.toFun).into T).app
      ((mappingIso F Y T).right q)).symm
  rw [e]
  intro K U V i
  exact Pasting.TrivialFibration.seq
    (Pasting.TrivialFibration.seq (mappingIso F Y T).symm.trivial k) (mappingIso F X T).trivial i
end Index

end
end Positive
end WeakUnits.Theta
