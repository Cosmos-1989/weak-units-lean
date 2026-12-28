module
public import Geometry.BoundaryMapDetection

@[expose] public section

/-! # Dwyer–Kan equivalences on the actual maps of iterated topological fibres -/

namespace WeakUnits.Geometry.RecognitionTest
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive ComponentsOfSpace
open Cells Cells.Native Cells.Native.Recognition
open Tower.Coord (name read equivalent)
open Labels.Joint (individual)
open Outer (CompleteSegal)
open Rect.Multi (Top)
noncomputable section
variable {B : Type} {n d w : ℕ} {S : Signature B d w}
open Tower.Coord (head)
namespace LabelMap
variable {D : Type} {T : Signature D d w} {f : FaceMap S T}

section
variable {A : Layer S} {A' : Layer T} {h : d < w}
    {U : Tower w A.next n} {V : Tower w A'.next n}
    {l : Step f A A'} {p : Tower.Strict l.next U V}
    {Y : B → Pre (theta (n+1))} {Z : D → Pre (theta (n+1))}
    {q : Recognition.Family (.step h A U) Y} {r : Recognition.Family (.step h A' V) Z}
    (g : LabelSquare (.step l p) q r) (b : A.Ends)

theorem hom_top (k : ∀ i, CompleteSegal (Y i)) (t : ∀ i, Top (Y i)) (i : A.Ends) :
    Top (Labels.room i (q i.wall)) := (t i.wall).homs (k _) _ _

theorem equivalence_on_fibre (e : equivalence (atPoint g.next b)) :
    equivalence (onFibre g b) := by
  obtain ⟨i,s⟩ := e
  refine ⟨((fibreChart q b).symm.toHomotopyEquiv.trans i).trans
    (fibreChart r (l.next.map b)).toHomotopyEquiv,?_⟩
  apply ContinuousMap.ext
  exact fun x => congrArg (fibreChart r _) (ContinuousMap.congr_fun s ((fibreChart q b).symm x))

end

variable {U : Tower w S n} {V : Tower w T n} {p : Tower.Strict f U V}
    {Y : B → Pre (theta n)} {Z : D → Pre (theta n)} {q : Recognition.Family U Y}
    {r : Recognition.Family V Z} (g : LabelSquare p q r)
    (k : ∀ i, CompleteSegal (Y i)) (m : ∀ j, CompleteSegal (Z j))
    (t : ∀ i, Top (Y i)) (u : ∀ j, Top (Z j)) (a : Covers U q) (b : Covers V r)

include k m t u a b

theorem to_equivalences (h : p.cellDK) : AllMaps equivalence g := by
  have j := (g.detects k m t u a b).mp h
  induction p with
  | last l => exact fun i => of_hequiv (j i _)
  | step l p ih =>
    have k' := hom_complete q k
    have m' := hom_complete r m
    have t' := hom_top (q := q) k t
    have u' := hom_top (q := r) m u
    have j' := (g.next.detects k' m' t' u' a.2 b.2).mp h.2
    have z := ih g.next k' m' t' u' a.2 b.2 h.2 j'
    exact ⟨fun i => of_hequiv (j i _),fun i => equivalence_on_fibre g i (root _ z i),z⟩

theorem iff_components : p.cellDK ↔ AllMaps onComponents g :=
  ⟨fun h => components_of_equivalence g (to_equivalences g k m t u a b h),
    detect g (exact_cells q k t a) (exact_cells r m u b)⟩

theorem iff_equivalences : p.cellDK ↔ AllMaps equivalence g :=
  ⟨to_equivalences g k m t u a b,fun h =>
    (iff_components g k m t u a b).mpr (components_of_equivalence g h)⟩

end LabelMap
end
end WeakUnits.Geometry.RecognitionTest
