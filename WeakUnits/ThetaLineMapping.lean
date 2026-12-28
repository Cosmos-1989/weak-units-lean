module
public import WeakUnits.ThetaLineFibrancy
public import WeakUnits.CoreTests

@[expose] public section

/-! # An isomorphism of the two vertical function complexes on the ordinal category -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (theta 1)}

abbrev parameter (m : Nat) := vert 1 (asSpace (Pasting.simplex m))
abbrev domain (m : Nat) := Kan.simplex (zero 1) m

def includeP (m : Nat) : Hom (parameter m) (domain m) where
  app {p _} t := (Op.drop p,Coordinates.simplex t)
  nat _ _ _ := Prod.ext (Op.to_zero _).symm rfl

def selectP (m : Nat) : Hom (domain m) (parameter m) :=
  ⟨fun x => ordinal x.2,fun _ _ _ => rfl⟩

def forward (A : Space.{0} 1) (S : Pre (theta 1)) :
    Map (axis (MapSpace A (read S)) ()) ((present A).maps S) where
  app {m} t := decode ((prodMap (Hom.id A) (includeP m)).comp t)
  natural _ _ := rfl

def back (A : Space.{0} 1) (S : Pre (theta 1)) :
    Map ((present A).maps S) (axis (MapSpace A (read S)) ()) where
  app {m} t := (prodMap (Hom.id A) (selectP m)).comp
    (encode (A := prod A (parameter m)) t)
  natural _ _ := rfl

def mapping (A : Space.{0} 1) (S : Pre (theta 1)) :
    Pasting.SimpIso (axis (MapSpace A (read S)) ()) ((present A).maps S) where
  to := forward A S
  inv := back A S
  left t := Hom.ext fun _ => congrArg t.app (Prod.ext rfl (Prod.ext (Op.to_zero _).symm rfl))
  right _ := rfl

theorem natural (i : Hom A B) (S : Pre (theta 1)) :
    (asMap (Kan.restrict i (read S))).thenMap (forward A S) =
      (forward B S).thenMap ((indexed i).into S) := rfl

theorem restriction (i : Hom A B) (S : Pre (theta 1)) :
    Trivial (Kan.restrict i (read S)) ↔ TrivialFibration ((indexed i).into S) := by
  constructor
  · intro h
    exact TrivialFibration.seq (TrivialFibration.seq (mapping B S).symm.trivial
      (trivial_map h)) (mapping A S).trivial
  intro h
  have a : ((forward B S).thenMap ((indexed i).into S)).thenMap (back A S) =
      asMap (Kan.restrict i (read S)) :=
    Map.ext fun t => (mapping A S).left ((asMap (Kan.restrict i (read S))).app t)
  have e : TrivialFibration (asMap (Kan.restrict i (read S))) := by
    rw [← a]
    exact TrivialFibration.seq (TrivialFibration.seq (mapping B S).trivial h)
      (mapping A S).symm.trivial
  exact trivial_hom e

end Line

end
end WeakUnits.Rezk.Kan.Basis
