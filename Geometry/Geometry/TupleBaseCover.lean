module
public import Geometry.FibreCover
public import Geometry.VaryingTupleTransport

@[expose] public section

/-! # The degeneracy map from the tuple of object spaces to the inner vertex product -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForTupleBaseCover : ModelCategory SSet.{0} := KanQuillen.model
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open MarkedCompletion
open Presented (fibrantDiagrams)
namespace Detection
variable {I : Theta.Cat} {U V : Full (delta I)}
variable (Y : Full (delta I)) (m : ℕ) (a : (Shape I)ᵒᵖ)

open Prolong.Full (rows Regular)
open Prolong.Fixed (labels centre)

abbrev entries := fun _ : Fin (m+1) => lane (read Y) 0

abbrev tuples := diagram (Pasting.Families.pi (fun _ : Fin (m+1) => centre (rows (read Y))))

def assemble : tuples Y m ⟶ (vertices Y m).obj a :=
  arrow (labels (rows (read Y)) m a.unop) ≫ (Explicit.prodIso (entries Y m)).hom.app a

theorem weak (h : Regular (read Y)) : WeakEquivalence (assemble Y m a) := by
  let u := labels (rows (read Y)) m a.unop
  have e : Pasting.HEquiv u := Pasting.Families.equiv
    (f := fun _ : Fin (m+1) => Prolong.Fixed.constant (rows (read Y)) a.unop)
    (fun _ => h.zero _) (fun _ => Probes.object_kan h.fibrant _)
    (fun _ => Probes.object_kan h.fibrant _)
  have w : WeakEquivalence (arrow u) :=
    (KanQuillen.weak _).mpr ((Small.weak_iff _).mpr (Pasting.KanTest.of_equiv e))
  let t := (Explicit.prodIso (entries Y m)).app a
  have wt : WeakEquivalence t.hom := by infer_instance
  have comp {X Z W : SSet.{0}} {i : X ⟶ Z} {j : Z ⟶ W}
      (_ : WeakEquivalence i) (_ : WeakEquivalence j) : WeakEquivalence (i ≫ j) := by
    infer_instance
  exact comp w wt

def pointIso : (Δ[0] : SSet.{0}) ≅ (⊤_ (Full I)).obj a :=
  SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
    (IsTerminal.isTerminalObj ((evaluation _ SSet.{0}).obj a) _ terminalIsTerminal)

end Detection
end
end WeakUnits.Geometry.Sites.InnerTuples
