module
public import WeakUnits.EnrichedExhaustion

@[expose] public section

/-! # Completion of the simplicial presheaf nerve preserves the actual mapping complexes -/

namespace WeakUnits.Rezk.Kan.Enriched
open Tamsamani Transfer
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
open MG (Chain Labelled)
open Pasting (Simp Map SimpIso KanObject KanFibration TrivialFibration HEquiv)
open Classical
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {m n k l : Nat}
  {I : Type} {U : I → (diagrams M).Obj}

open MG (fixedHom onArrows)
variable {X Y : (diagrams M).Obj}

abbrev atObject (X : (diagrams M).Obj) :=
  (CSS.unit (strings M)).app (vertex X)

def realizeMaps (X Y : (diagrams M).Obj) :
    Hom (asSpace (X.val.maps Y.val))
      (fixedHom (CSS.completion (strings M)) (atObject X) (atObject Y)) :=
  (arrow X Y).comp (onArrows (CSS.unit (strings M)) (vertex X) (vertex Y))

theorem arrow_invertible (X Y : (diagrams M).Obj) : Invertible (arrow X Y) :=
  ⟨recover X Y,by rw [retract]; exact .refl _,by rw [inverse]; exact .refl _⟩

theorem realizes (P : Theory M) (X Y : (diagrams M).Obj) : Invertible (realizeMaps X Y) :=
  (arrow_invertible X Y).comp ((Full.dk P).arrows _ _)

theorem all_strings (P : Theory M) (a : Tuple (strings M) m) :
    Invertible (fibreNat (CSS.unit (strings M)) a) :=
  (Full.dk P).strings a

theorem every_object (P : Theory M) :
    Function.Surjective (pcMap (CSS.unit (strings M)) (zero 1)) :=
  (Full.dk P).objects

end
end WeakUnits.Rezk.Kan.Enriched
