module
public import WeakUnits.CellGlobe
public import WeakUnits.NativeBeadReading
public import WeakUnits.IndexedProjections

@[expose] public section

/-! # Recovering the cell and its entire boundary from each of the three generating globes -/
namespace WeakUnits.Theta.Indexed.Generation
open Site Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels CellLevel
open Bundle (Total move)
open Native.String (readBead peel)
open Theta.Collapse.Wreath (susp)
noncomputable section
def read₁ (A : Four.{0}) (t : (nerve₁ A).obj (peak 1)) : Total A.one :=
  readBead (constant A.one (site 0)) (theta 0).pt t

def read₂ (A : Four.{0}) (t : (nerve₂ A).obj (peak 2)) : Total A.two :=
  let N := constant A.two (site 0)
  let u := readBead (grow (by decide) N) (susp (theta 0).pt) t
  peel N (theta 0).pt u

def read₃ (A : Four.{0}) (t : (nerve₃ A).obj (peak 3)) : Total A.three :=
  let u := readBead (AtThree.first A) (susp (susp (theta 0).pt)) t
  let v := peel (AtThree.middle A) (susp (theta 0).pt) u
  peel (AtThree.last A) (theta 0).pt v

theorem inj₁ (A : Four.{0}) : Function.Injective (cell₁ A) :=
  fun _ _ h => congrArg (read₁ A) h

theorem inj₂ (A : Four.{0}) : Function.Injective (cell₂ A) :=
  fun _ _ h => congrArg (read₂ A) h

theorem inj₃ (A : Four.{0}) : Function.Injective (cell₃ A) :=
  fun _ _ h => congrArg (read₃ A) h

def gen {B : Type} {d : Nat} (S : Signature B d) {L : B → Type} (i : Sigma L) :
    Total (free S L) := ⟨i.1,includeGen S i.2⟩

end
end WeakUnits.Theta.Indexed.Generation
