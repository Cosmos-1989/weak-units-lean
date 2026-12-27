module
public import WeakUnits.ParameterCoextension
public import WeakUnits.VerticalFamilyDiagonal
public import WeakUnits.TamCoordinates

@[expose] public section

/-! # The enriched nerve and the parameterized classifying diagram -/

namespace WeakUnits.Rezk.Kan.Enriched
open Tamsamani Transfer
open MG (Chain column read ordinary Ids)
open MG.Axis
open Ordinary (Relative RelFun)
open CutMaps.Nerve (ordinal)
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {m n k l : Nat}
  {K : Space.{1} 0} {Z : Space.{1} 1}

abbrev atDegree (M : Theta.Pre C → Prop) (k : Nat) :=
  Theta.Positive.Parameters.family M (Pasting.simplex k)

def operator (M : Theta.Pre C → Prop) (s : Delta k l) :
    RelFun (atDegree M l) (atDegree M k) :=
  Theta.Positive.Parameters.reindex M (Theta.Site.simplexMap (Coordinates.ordinal s))

/-- The horizontal strings have fixed objects. All arrows share one
vertical simplicial parameter and are composed pointwise. -/
def strings (M : Theta.Pre C → Prop) : Space.{1} 1 where
  pt p k := Chain (atDegree M k) p.1
  res {p _ _ _} i s x := (MG.onOrdinary (operator M s)).app (p := p) (k := 0) (x.pull i.1)
  ident _ := rfl
  comp _ _ _ _ _ := rfl

/-- The first horizontal coordinate records strings of weak
transformations. The second records arbitrary maps of diagrams. -/
def grids (M : Theta.Pre C → Prop) : Space.{1} 2 where
  pt p k := Grid (atDegree M k) (ordinal p.1) (ordinal p.2.1)
  res i s x := send (operator M s) (Rezk.pull (ordinalMap i.1) (ordinalMap i.2.1) x)
  ident _ := rfl
  comp _ _ _ _ _ := rfl

abbrev marked (M : Theta.Pre C → Prop) := MG.face ver (grids M)
abbrev both (M : Theta.Pre C → Prop) := MG.face hor (grids M)

def includeStrings (M : Theta.Pre C → Prop) : Hom (strings M) (marked M) :=
  ⟨fun x => column (Theta.Positive.Parameters.ids M _) x _,fun _ _ _ => rfl⟩

def sectionMap (M : Theta.Pre C → Prop) : Hom (strings M) (both M) :=
  ⟨fun x => column (Theta.Positive.Parameters.ids M _) x _,fun _ _ _ => rfl⟩

def diagonal (M : Theta.Pre C → Prop) : Hom (both M) (strings M) :=
  ⟨fun x => MG.read x,fun _ _ _ => rfl⟩

theorem retraction (M : Theta.Pre C → Prop) :
    (sectionMap M).comp (diagonal M) = Hom.id _ := rfl

theorem mono (M : Theta.Pre C → Prop) : Mono (includeStrings M) := by
  intro p k x y e
  exact MG.mono_include (Theta.Positive.Parameters.ids M (Pasting.simplex k)) p k e

def liftOrdinary (M : Theta.Pre C → Prop) : Hom (ordinary (diagrams M)) (strings M) where
  app {p k} x := (MG.onOrdinary (Theta.Positive.Parameters.enter M (Pasting.simplex k))).app (p := p) (k := k) x
  nat _ _ _ := rfl

def liftNerve (M : Theta.Pre C → Prop) : Hom (Rezk.nerve (diagrams M)) (marked M) where
  app {_ k} x := send (Theta.Positive.Parameters.enter M (Pasting.simplex k)) x
  nat _ _ _ := rfl

theorem square (M : Theta.Pre C → Prop) :
    (liftOrdinary M).comp (includeStrings M) =
      (MG.includeNerve (Theory.model_ids M)).comp (liftNerve M) := rfl

end
end WeakUnits.Rezk.Kan.Enriched
