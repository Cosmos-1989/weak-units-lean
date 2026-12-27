module
public import Geometry.PresentationSpaces
public import Geometry.Subdivisions
public import WeakUnits.HorizontalLemma
public import WeakUnits.NamingIsomorphism
public import WeakUnits.PrimitiveCycle

@[expose] public section

/-! # Presentation spaces, vertical strings and naming of occurrences -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (presentations)
open Cells.Plane

open Cells.Plane.Band Cells.Plane.Panel
open Wiring.Address

variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {D : Widths U} {p : Alphabet.Word (two G)}

def asVertical (h : Panel.diagram D p) :
    Pasting.SimpIso (Bar.nerve (presentations p))
      (Bar.nerve (Division.category (readDisk p))) := by
  apply Classical.choice
  obtain ⟨f,g,l,r⟩ := vertical_strings h
  exact ⟨Pasting.Integral.isoOfInverse f g l r⟩

theorem lemma_10_1 (D : Widths U) (p : Alphabet.Word (two G)) :
    (¬ Panel.diagram D p → ContractibleSpace (space (Bar.nerve (presentations p)))) ∧
    (Panel.diagram D p →
      Nonempty (space (Bar.nerve (presentations p)) ≃ₜ
        space (Bar.nerve (Division.category (readDisk p))))) :=
  ⟨fun h => contracted_nerve (disconnected h).some,fun h => ⟨homeo (asVertical h)⟩⟩

theorem lemma_10_4 (D : Widths U) (h : ¬ (letters₂ G).generated p)
    (v : number D (readDisk p) ≤ 1) :
    ContractibleSpace (space (Bar.nerve (presentations p))) :=
  contracted_nerve (small D h v).some

def names (h : Panel.diagram D p) :
    Pasting.SimpIso (Bar.nerve (presentations p)) (Bar.nerve (presentations (name D p))) := by
  let k := naming D (p := p) ((Ports.connected_iff _ _).mp h)
  let i := Pasting.Integral.isoOfInverse (Term.change (erase G).nerve (name D p))
    k.inverse k.left k.right
  let j : Pasting.SimpIso (Bar.nerve (presentations ((erase G).word (name D p))))
      (Bar.nerve (presentations (name D p))) := i.symm
  exact Eq.mp (congrArg (fun t : Alphabet.Word (two G) =>
    Pasting.SimpIso (Bar.nerve (presentations t)) (Bar.nerve (presentations (name D p))))
    (forget_name D p)) j

end
end WeakUnits.Geometry
