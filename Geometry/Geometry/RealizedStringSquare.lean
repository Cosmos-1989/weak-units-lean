module
public import Geometry.TopologicalPadding
public import WeakUnits.ActualStringContraction

@[expose] public section

/-! # Geometric realization of the strict substitution square -/
namespace WeakUnits.Geometry.IntervalWords
open CategoryTheory Opposite
open scoped Simplicial
open Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (presentations)
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Panel Cells.Plane.Tiling
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x : Tile G} {r : Tile K} {n : Nat} {f : Subst G K} {p : Alphabet.Word (two G)}
noncomputable section
abbrev intervals (x : Tile G) := space (stringNerve x)
abbrev actual (p : Alphabet.Word (two G)) := space (Bar.nerve (presentations p))

def readHomeomorphism (h : Seamless (readDisk p)) :
    actual p ≃ₜ intervals (readDisk p) := homeo (presentationIso h)

theorem square (h : Seamless (readDisk p)) (k : Seamless (readDisk (f.word p))) :
    realize (Bar.induced (Term.change f.nerve p)) ≫ realize (presentationIso k).to =
      realize (presentationIso h).to ≫ realize (Bar.induced (substitute f (readDisk p))) := by
  rw [← realize_comp,← realize_comp,on_nerves h k]
  rfl

theorem interval_contraction {u : StringOf x → StringOf r} {c : StringOf r}
    (s : Steps x r n u (fun _ => c)) :
    (realize (Bar.induced (stringMap s.ordered.1))).hom.Nullhomotopic :=
  null_fixed s.contract

theorem contraction (h : Seamless (readDisk p)) (k : Seamless (readDisk (f.word p)))
    {c : StringOf (f.act (readDisk p))}
    (s : Steps (readDisk p) (f.act (readDisk p)) n (replace f) (fun _ => c)) :
    (realize (Bar.induced (Term.change f.nerve p))).hom.Nullhomotopic := by
  obtain ⟨_,e⟩ := actual_contract h k s
  exact null_fixed e

end
end WeakUnits.Geometry.IntervalWords
