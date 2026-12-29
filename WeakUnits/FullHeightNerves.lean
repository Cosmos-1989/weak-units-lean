module
public import WeakUnits.ExactHeightLabels
public import WeakUnits.NerveEmptyHeights

@[expose] public section

/-! # All three height changes on the nerves and the specified strict maps -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Cells.Native.FreeSource
open Indexed Cells.Plane Cells.Plane.Comparison
variable {n : Nat} {N : System initial.{0} (site n)} {M : System initial.{0} (site (n+1))}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {K : (free (PathCode.paths E).next G).Ends → Type}
    {P : Four.{0}} {R : Pre (siteCat 4)}
variable {Q : Four.{0}} (R : Pre (siteCat 4))

def move₁ {P : Four.{0}} (h : ∀ c, P.two.X c → False) :
    Domains (nerve₁ P) (Presents.lower₁ R) (nerve₂ P) (Presents.lower₂ R) :=
  (slice₁ P).domains (emptyEnd _) (emptyEnd _) (empty₂ h) _

def move₂ {P : Four.{0}} (h : ∀ c, P.three.X c → False) :
    Domains (nerve₂ P) (Presents.lower₂ R) (nerve₃ P) (Presents.lower₃ R) :=
  (slice₂ P).domains (emptyEnd _) (emptyEnd _) (empty₃ h) _

def move₃ {P : Four.{0}} (h : ∀ c, P.four.X c → False) :
    Domains (nerve₃ P) (Presents.lower₃ R) (nerve₄ P) R :=
  (slice₃ P).domains (emptyEnd _) (emptyEnd _) (empty₄ h) _

variable {R} (b : AtThree.FullLabels Q R) (f : StrictMap P Q)

theorem track₁ (h : ∀ c, P.two.X c → False) :
    (move₁ R h).total.to.app ((on₁ f).seq (lab₁ b)).label =
      ((on₂ f).seq (lab₂ b)).label :=
  (slice₁ P).labels_match _ _ _ _ _ (fun _ t => congrArg (lab₂ b).app (comm₁ f t))

theorem track₂ (h : ∀ c, P.three.X c → False) :
    (move₂ R h).total.to.app ((on₂ f).seq (lab₂ b)).label =
      ((on₃ f).seq (lab₃ b)).label :=
  (slice₂ P).labels_match _ _ _ _ _ (fun _ t => congrArg (lab₃ b).app (comm₂ f t))

theorem track₃ (h : ∀ c, P.four.X c → False) :
    (move₃ R h).total.to.app ((on₃ f).seq (lab₃ b)).label =
      ((on₄ f).seq b).label :=
  (slice₃ P).labels_match _ _ _ _ _ (fun _ t => congrArg b.app (comm₃ f t))

end
end WeakUnits.Theta.Positive.PureSite.Extension
