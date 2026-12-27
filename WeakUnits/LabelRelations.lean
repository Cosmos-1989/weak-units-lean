module
public import WeakUnits.DetectFour

@[expose] public section

/-! # Component relations in the canonical pure labelling -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}

namespace CellLevel
variable {n : Nat} (L : CellLevel n) (Y : Pre (siteCat (n+1)))
    (l : NatMap (L.hi.nerve A) (Y.level 0)) (w : L.wall A)

abbrev linked (x y : (L.layer A).X w) :=
  Rel (boundaryMap Y) (l.app (L.disk ⟨w,x⟩)) (l.app (L.disk ⟨w,y⟩))

theorem linked_iff (x y : (L.layer A).X w) :
    L.linked Y l w x y ↔ L.componentOf Y l w x = L.componentOf Y l w y := by
  constructor
  · intro h
    exact to_fibre ((L.relative_iff Y).mp h)
  intro e
  exact (L.relative_iff Y).mpr (from_fibre e)

end CellLevel

/-- On each parallel boundary the fibre relation is exactly the
equivalence defined by the next layer of the strict object. -/
structure Recognizes (v : AtThree.FullLabels A Z) : Prop where
  objects : ∀ x y, StrictMap.rel0 A x y ↔ objectClass v x = objectClass v y
  one : ∀ w x y, A.rel1 w x y ↔ at₁.linked (Presents.lower₁ Z) (lab₁ v) w x y
  two : ∀ w x y, A.rel2 w x y ↔ at₂.linked (Presents.lower₂ Z) (lab₂ v) w x y
  three : ∀ w x y, A.rel3 w x y ↔ at₃.linked (Presents.lower₃ Z) (lab₃ v) w x y

namespace Classified
open FourNerve
variable (k : HomComparison A) (u : Presents (real A) Z)
include k

theorem recognizes : Recognizes (canonicalLabel u) where
  objects := detects_objects k u
  one w x y := by
    have h := (detects_arrows k u w).iff_rel x y
    rw [← lower₁] at h
    apply h.trans
    change _ ↔ Rel (boundaryMap _) ((lab₁ (canonicalLabel u)).app (cell₁ A ⟨w,x⟩))
      ((lab₁ (canonicalLabel u)).app (cell₁ A ⟨w,y⟩))
    erw [label₁ (v := canonicalLabel u) x,label₁ (v := canonicalLabel u) y,
      AtThree.read_edge,AtThree.read_edge]
    exact (at₁.relative_iff (Presents.lower₁ Z)).symm
  two w x y := by
    have h := (detects_planes k u w).iff_rel x y
    rw [← lower₂] at h
    apply h.trans
    change _ ↔ Rel (boundaryMap _) ((lab₂ (canonicalLabel u)).app (cell₂ A ⟨w,x⟩))
      ((lab₂ (canonicalLabel u)).app (cell₂ A ⟨w,y⟩))
    erw [label₂ (v := canonicalLabel u) x,label₂ (v := canonicalLabel u) y,
      AtThree.read_plane,AtThree.read_plane]
    exact (at₂.relative_iff (Presents.lower₂ Z)).symm
  three w x y := by
    have h := (detects_cubes k u w).iff_rel x y
    rw [← lower₃] at h
    apply h.trans
    change _ ↔ Rel (boundaryMap _) (AtThree.cube (lab₃ (canonicalLabel u)) x)
      (AtThree.cube (lab₃ (canonicalLabel u)) y)
    erw [AtThree.read_cube,AtThree.read_cube]
    exact (at₃.relative_iff (Presents.lower₃ Z)).symm

end Classified

theorem canonical_recognition (r : FourNerve.Recursive A) (u : Presents (FourNerve.real A) Z) :
    Recognizes (canonicalLabel u) := Classified.recognizes r.comparisons u

end
end WeakUnits.Theta.Indexed
