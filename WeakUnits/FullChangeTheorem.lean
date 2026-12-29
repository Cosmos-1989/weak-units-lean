module
public import WeakUnits.RaisedStrictInput
public import WeakUnits.SectionNine

@[expose] public section

/-! # Lemma 11.1 on an arbitrary subpresheaf of the four-dimensional nerve -/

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
open Pasting.Arc (atEnd Joins)
open Domains (onPart)
variable (a b : StrictInput G R)

/-- A chosen extension of the changed path is only required to agree on
the old skeleton. Its two endpoints are the changed strict inputs. -/
theorem lemma_11_1 {T : Pre (theta 4)} (u : Presents T R)
    (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
    (l : PureRows.Comparison u a.label) (r : PureRows.Comparison u b.label)
    (t : a.Assignment) (s : b.Assignment) (m : a.equivalent t)
    {D : Part (nerve₄ (free₂ G))} (i : Below (core R G) D)
    {g h : (Site.space (core R G) R).obj 1}
    (e : onPart (core R G) (fourScene a) = atEnd g 0)
    (f : onPart (core R G) (fourScene b) = atEnd g 1)
    (same : (select R (old R G)).app g = (select R (old R G)).app h)
    (w : Joins (select R i) h (onPart D (fourScene (a.replace t)))
      (onPart D (fourScene (b.replace s)))) :
    Joins (select R i) g (onPart D (fourScene a)) (onPart D (fourScene b)) := by
  obtain ⟨C,rfl⟩ := on_two R G D
  let H := height₂ R G
  have j : Below (letters₂ G).core C := H.reflect i
  obtain ⟨g,rfl⟩ := (H.compare (letters₂ G).core).onto 1 g
  obtain ⟨h,rfl⟩ := (H.compare (letters₂ G).core).onto 1 h
  apply (H.joins j g a.scene b.scene).mpr
  exact a.lemma_11_1_of_equivalence b u k z ((PureRows.section_nine k z u).mp l)
    ((PureRows.section_nine k z u).mp r) t s m j ((H.at_end g a.scene 0).mp e)
    ((H.at_end g b.scene 1).mp f) ((H.old_path (letters₂ G).letterGlobes.old).mp same)
    ((H.joins j h (a.replace t).scene (b.replace s).scene).mp w)

end
end WeakUnits.Theta.Positive.PureSite.Extension
