module
public import WeakUnits.FactorSubstitution

@[expose] public section

/-! # Naturality of the principal obstruction under substitution of terms -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

variable (f : Site.NatMap P Q)

open Bar Bar.Diagram.Base
open Pasting (Homotopic)
open Pasting.Fillers (Acyclic)
namespace Step
variable (A : Step p) (H : Step (f.app p))
    (h : ∀ q, A.old q → H.old (f.app q))
    {Y : Pre (siteCat n)} {K : Simp} {U : Pasting.Sub K}
    (d : Problem H.smaller Y U)

abbrev problem := (transfer f A H h).pull d

def onPresentations : Bar.Diagram.NatMap ((H.stage.family d).reindex (transport f A H))
    (A.stage.family (problem f A H h d)) where
  val i := (transfer f A H h).localMap d i.label
  natural _ _ := rfl

def onGlobe : Map (H.stage.target d) (A.stage.target (problem f A H h d)) :=
  (transfer f A H h).localMap d A.topCell

def onCones : Map (H.stage.family d).limit (A.stage.family (problem f A H h d)).limit :=
  ((H.stage.family d).restrict (transport f A H)).thenMap (onPresentations f A H h d).onLimit

theorem natural (s : (H.stage.family d).limit.obj 0) :
    A.stage.obstruction (problem f A H h d) ((onCones f A H h d).app s) =
      ((induced (transport f A H)).thenMap (H.stage.obstruction d s)).thenMap
        (onGlobe f A H h d) := rfl

/-- The obstruction read in the category of active refinements. -/
abbrev atNerve {p : Cell P} (A : Step p) (d : Problem A.smaller Y U)
    (s : (A.stage.family d).limit.obj 0) :=
  (induced A.encode).thenMap (A.stage.obstruction d s)

theorem substitution (s : (H.stage.family d).limit.obj 0) :
    A.atNerve (problem f A H h d) ((onCones f A H h d).app s) =
      ((induced (change f p)).thenMap (H.atNerve d s)).thenMap (onGlobe f A H h d) := rfl

end Step

end Term

end
end WeakUnits.Theta.Positive.PureSite
