module
public import WeakUnits.TransferOnPairs

@[expose] public section

/-! # Detection of equivalences across the paired diagram -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}
variable {J : Category.{0,0}} {a : J.Obj} {R : Target J (siteCat 4)} {B : Sides R}
    {D : J.Obj → Four.{0}} {F : StrictAction D} {P : Span B F}
    {n : Nat} {L : CellLevel n} {T : Target J (siteCat (n+1))}

namespace Stage₀

theorem agrees {B : Sides R} (t : Triple B a) :
    objectClass ((B.labelled 0).mark a) (t.obj 0) =
      objectClass ((B.labelled 1).mark a) (t.obj 1) := by
  have e := Pasting.Arc.same t.edge
  rw [t.ends,t.ends] at e
  exact e

end Stage₀
namespace PairedTower
variable (p : PairedTower B) (H : Common R) (c : B.Comparison)
    (d : Recognizes ((B.labelled 1).mark a))

include p H c d in
/-- Recognition by one labelling implies recognition by the other.
The proof compares the two projections on paired generators only. -/
theorem transfer : Recognizes ((B.labelled 0).mark a) where
  objects x y := by
    obtain ⟨u,rfl⟩ := (p.projections H c a 0).obj x
    obtain ⟨v,rfl⟩ := (p.projections H c a 0).obj y
    refine ((p.projections H c a 0).detects₀ u v).symm.trans
      (((p.projections H c a 1).detects₀ u v).trans ((d.objects _ _).trans ?_))
    exact ⟨fun e => (Stage₀.agrees u).trans (e.trans (Stage₀.agrees v).symm),
      fun e => (Stage₀.agrees u).symm.trans (e.trans (Stage₀.agrees v))⟩
  one := by
    refine (Stage₀.next B).transfer (a := a) rims₁ (H.presents a).lower.lower.lower.fibrant
      (first_coverage c.toLowerCoverage) (p.projections H c a 0).wall₁
      (B.obj 0 a).rel1 (B.obj 1 a).rel1 ?_ d.one
    intro w x y
    exact ((p.projections H c a 0).detects₁ w (includeGen _ x) (includeGen _ y)).symm.trans
      ((p.projections H c a 1).detects₁ w (includeGen _ x) (includeGen _ y))
  two := by
    refine p.first.next.transfer (a := a) rims₂ (H.presents a).lower.lower.fibrant
      (p.second_coverage c.toLowerCoverage) (p.projections H c a 0).wall₂
      (B.obj 0 a).rel2 (B.obj 1 a).rel2 ?_ d.two
    intro w x y
    exact ((p.projections H c a 0).detects₂ w (includeGen _ x) (includeGen _ y)).symm.trans
      ((p.projections H c a 1).detects₂ w (includeGen _ x) (includeGen _ y))
  three := by
    refine p.second.next.transfer (a := a) rims₃ (H.presents a).lower.fibrant
      (p.third_coverage c.toLowerCoverage) (p.projections H c a 0).wall₃
      (B.obj 0 a).rel3 (B.obj 1 a).rel3 ?_ d.three
    intro w x y
    exact ((p.projections H c a 0).detects₃ w (includeGen _ x) (includeGen _ y)).symm.trans
      ((p.projections H c a 1).detects₃ w (includeGen _ x) (includeGen _ y))

end PairedTower

theorem Sides.transfer (H : Common R) (c : B.Comparison) (d : Recognizes ((B.labelled 1).mark a)) :
    Recognizes ((B.labelled 0).mark a) :=
  (PairedTower.build B H c.middle).transfer H c d

end
end WeakUnits.Theta.Indexed
