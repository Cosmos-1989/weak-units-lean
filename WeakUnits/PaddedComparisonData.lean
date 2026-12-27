module
public import WeakUnits.PaddedInputs
public import WeakUnits.BranchComparison

@[expose] public section

/-! # Separating the labelled contraction and the changes of endpoint values -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison
variable {Y : Pre (siteCat 2)}

open PathCode Ribbon
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}


/-- A condition on the substitution of labelled diagrams alone.
    The nullhomotopy is on the nerves of *presentations*, with their labels. -/
def ContractsPadding (E : (objects O).Ends → Type) : Prop :=
  ∀ {G : (paths E).Ends → Type} (p : Alphabet.Word (two G)),
  Seamless (readDisk p) → 2 ≤ number (widths E) (readDisk p) →
  ∃ (M : Nat) (s : Construction.Ends p), ∃ j,
    Pasting.Homotopic (Bar.induced (Term.change (Construction.substitution p M s).nerve
      (name (widths E) p))) (Bar.induced (Bar.fix (Term.presentations (name (widths E) p)) j))

structure ClassData {S : Term.Source Y} {w : S.terms.New} (F : S.Substitution w) where
  representatives : ∀ j, Globes.Representatives (S.globes w) (S.roots w)
    (Globes.pair (S.faces w j) (F.faces j))
  available : ∀ i, Nonempty ((representatives 0).letters i)

namespace Values
variable (v : Values (paths E) Y)

def Changes (η : v.Units) : Prop :=
  ∀ {G : (paths E).Ends → Type} (a : Domain G) (f : v.Assignment G)
    (w : a.terms.New) (R : Paths.Amount G) h, Nonempty (ClassData (v.insert η f a w R h))

def Previous (r : Paths.Rank) : Prop :=
  ∀ {G : (paths E).Ends → Type} (a : Domain G) (f : v.Assignment G)
    (w : a.terms.New), Paths.order (Paths.rank (widths E) (readDisk w.val)) r →
    (v.problem a f).Ready w

end Values

end Comparison

end
end WeakUnits.Cells.Plane
