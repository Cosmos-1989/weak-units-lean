module
public import WeakUnits.ComparisonForStrictMaps
public import WeakUnits.FreeThreeComparison
public import WeakUnits.WordPathTheorem
public import WeakUnits.FillerFrames

@[expose] public section

/-! # Relative comparison over a prescribed path on the generating globes

In each degree we obtain an actual contraction of the strict fibre,
including the version for an arbitrary factor-closed family. -/
namespace WeakUnits
open Theta Theta.Site Theta.Collapse Theta.Positive Theta.Positive.PureSite
open Pasting (Contraction)
open Pasting.Fillers (terminate)
noncomputable section

namespace Theta.Site.PathRestriction
variable {X Y : Pasting.Simp}

def Contracts (p : Pasting.Map X Y) (e : Fin 2 → X.obj 0) : Prop :=
  ∀ g : Y.obj 1, (∀ j, p.app (e j) = Pasting.Arc.atEnd g j) →
    Nonempty (Contraction (terminate (Indexed.Extensions p e g)))

theorem All.contracts {p : Pasting.Map X Y} {e : Fin 2 → X.obj 0} (h : All p e) :
    Contracts p e := fun g k => Pasting.Fillers.Acyclic.contraction (h g k)

end Theta.Site.PathRestriction

namespace RelativeComparison
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison Cells.Plane.PathCode
open PureSite.Term (sections)
open PathRestriction (Contracts)
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
    {T : Pre (theta 4)} {R : Pre (siteCat 4)}
    (u : Presents T R) (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
include u k z

open Rewriting.Incidence.Pure in
theorem paths {I : Type} (A : Rewriting.Incidence I)
    (e : Fin 2 → (space (full (nerve A)) (Presents.lower₁ R)).obj 0) :
    Contracts (select (Presents.lower₁ R) (top (core A))) e :=
  PathRestriction.All.contracts (relative_comparison₁ A u k z e)

open Rewriting.Incidence.Pure in
theorem path_family {I : Type} {A : Rewriting.Incidence I} {D : Word A → Prop}
    (h : PureSite.Term.Closed D) (i : ∀ ⦃w⦄, generators A w → D w)
    (e : Fin 2 → (space (sections h) (Presents.lower₁ R)).obj 0) :
    Contracts (select (Presents.lower₁ R) (family h i).initial) e :=
  PathRestriction.All.contracts (relative h i (u.degree₁ k z).fibrant e)

theorem planes {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    (F : Fin 2 → StrictInput G R) (h : ∀ j, AtThree.Coverage (F j).label) :
    Contracts (select (Presents.lower₂ R) (top (letters₂ G).core)) (fun j => (F j).scene) :=
  PathRestriction.All.contracts (StrictInput.on_all u k z F h)

theorem plane_family {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    (F : Fin 2 → StrictInput G R) (h : ∀ j, AtThree.Coverage (F j).label) (a : Domain G) :
    Contracts (select (Presents.lower₂ R) a.terms.initial) (StrictInput.onDomain F a) :=
  PathRestriction.All.contracts (StrictInput.relative u k z F h a)

theorem volumes (G : V.Ends → Type)
    (e : Fin 2 → (space (full (pureNerve (three G))) (Presents.lower₃ R)).obj 0) :
    Contracts (select (Presents.lower₃ R) (top (letters₃ G).core)) e :=
  PathRestriction.All.contracts (comparison₃ u k z G e)

theorem volume_family {G : V.Ends → Type} {D : Alphabet.Word (three G) → Prop}
    (h : PureSite.Term.Closed D) (i : ∀ ⦃x⦄, (letters₃ G).generated x → D x)
    (e : Fin 2 → (space (sections h) (Presents.lower₃ R)).obj 0) :
    Contracts (select (Presents.lower₃ R) ((letters₃ G).family h i).initial) e :=
  PathRestriction.All.contracts (relative_comparison₃ u k z G h i e)

end RelativeComparison
end
end WeakUnits
