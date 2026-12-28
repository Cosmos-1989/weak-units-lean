module
public import Geometry.MappingWhiskering
public import Geometry.LocalizedLabellings
public import WeakUnits.LabelSquares
public import WeakUnits.LabelKanSpaces

@[expose] public section

/-! # Naturality on all three sites as homotopies of Mathlib simplicial maps -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post


open Cells Cells.Native
open Sites (Mapping component)
open Sites.Presented (topTheta)
open Multi.Global (completedInput truncatedGrid)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Global
open SSet (π₀ mapπ₀)
open Large (raiseComponents)

namespace StrictLabels
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Enriched (asSpace)
open Enriched.Labels (valid positive pureSite rectangles)
open SegalFibre (Detected detect)
open Enriched.Labels (Square pullPure)
open TupleFrame (enlarge enter leave)
variable {A B D : Globular.Model 4}

variable {K L : Tamsamani.Space.{1} 0} {R S : Pasting.Simp}

/-- The comparison square on the chosen localizations of both Hom spaces. -/
def Natural (a : Tamsamani.Hom K L) (f : Tamsamani.Hom K (asSpace R))
    (g : Tamsamani.Hom L (asSpace S)) (b : Pasting.Map R S) :=
  Nonempty (SSet.Homotopy
    (Large.induced a ≫ Large.induced (g.comp (enter _)))
    (Large.induced (f.comp (enter _)) ≫
      Large.induced (((leave _).comp (Basis.asHom b)).comp (enter _))))

theorem natural {a : Tamsamani.Hom K L} {f : Tamsamani.Hom K (asSpace R)}
    {g : Tamsamani.Hom L (asSpace S)} {b : Pasting.Map R S}
    (e : Square a f g b) (h : Fibrant (asSpace S)) : Natural a f g b :=
  Sites.Presented.simplicial_homotopy (e.post (enter _)) (Basis.up_fibrant h)

def marked (f : Globular.Arrow A B) : Marking.Hom (marks A) (marks B) :=
  Cells.Native.Labels.arrowAt f.marked .unit

abbrev precompose (f : Globular.Arrow A B) (D : Globular.Model 4) :=
  MG.before (identities (Globular.source 4)) f D

abbrev postcompose (A : Globular.Model 4) (g : Globular.Arrow B D) :=
  MG.after (identities (Globular.source 4)) A g

theorem before (f : Globular.Arrow A B) (D : Globular.Model 4) :
    Square (precompose f D) (toRealized B D) (toRealized A D) (f.send.into (target D)) :=
  (topTheta 4).pull_before (Sites.realize 4) f D

theorem after (A : Globular.Model 4) (g : Globular.Arrow B D) :
    Square (postcompose A g) (toRealized A B) (toRealized A D) (g.send.out (target A)) :=
  (topTheta 4).pull_after (Sites.realize 4) A g

theorem source_natural (f : Globular.Arrow A B) (D : Globular.Model 4) :
    Natural (precompose f D) (toValid B D) (toValid A D) ((marked f).pre (target D)) ∧
    Natural (precompose f D) (toPositive B D) (toPositive A D) ((marked f).before (target D)) ∧
    Natural (precompose f D) (toPure B D) (toPure A D)
      ((pullPure (marked f)).before ((target D).pull (PureSite.incl 4).toFun)) ∧
    Natural (precompose f D) (toRect B D) (toRect A D)
      ((Disks.moved (marked f)).before ((target D).pull (Rect.rho 4).toFun)) := by
  obtain ⟨v,p,t,r⟩ := Enriched.Labels.before (T := target D)
    (f := toRealized B D) (g := toRealized A D) (marked f) (before f D)
  have k : Outer.CompleteSegal (target D) := D.val.complete .unit
  exact ⟨natural v (Enriched.Labels.valid_kan _ k),natural p (Enriched.Labels.positive_kan _ k),
    natural t (Enriched.Labels.pure_kan _ k),natural r (Enriched.Labels.rect_kan _ k)⟩

theorem target_natural (A : Globular.Model 4) (g : Globular.Arrow B D) :
    Natural (postcompose A g) (toValid A B) (toValid A D) ((marks A).post g.send) ∧
    Natural (postcompose A g) (toPositive A B) (toPositive A D) ((marks A).after g.send) ∧
    Natural (postcompose A g) (toPure A B) (toPure A D)
      ((PureSite.marking (marks A)).after (g.send.pull (PureSite.incl 4).toFun)) ∧
    Natural (postcompose A g) (toRect A B) (toRect A D)
      ((Disks.rectMarks (marks A)).after (g.send.pull (Rect.rho 4).toFun)) := by
  obtain ⟨v,p,t,r⟩ := Enriched.Labels.after (A := marks A)
    (f := toRealized A B) (g := toRealized A D) g.send (after A g)
  have k : Outer.CompleteSegal (target D) := D.val.complete .unit
  exact ⟨natural v (Enriched.Labels.valid_kan _ k),natural p (Enriched.Labels.positive_kan _ k),
    natural t (Enriched.Labels.pure_kan _ k),natural r (Enriched.Labels.rect_kan _ k)⟩

end StrictLabels
end
end WeakUnits.Geometry.Localization
