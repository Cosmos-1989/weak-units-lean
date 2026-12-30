module
public import WeakUnits.PullbackOfPureLabels
public import WeakUnits.DefinitionSevenRealization

@[expose] public section

/-! # Strict DK refinements preserving prescribed equivalences of realized categories -/
namespace WeakUnits.Cells.DefinitionSeven
open Theta Theta.Site Theta.Indexed Theta.Positive Theta.Positive.PureSite
open Native.FourNerve
noncomputable section
variable {A B : source.Obj} {X : Pre (theta 4)}

/-- The same span commutes with the two given equivalences in the mapping
space of complete models. Its middle term is again recursively unital. -/
theorem covers_cospan (k : Outer.CompleteSegal X) (z : Rect.Multi.Top X)
    (p : Transform (real A.val) X) (q : Transform (real B.val) X)
    (e : Realization.Pointwise p) (f : Realization.Pointwise q) :
    ∃ C : source.Obj, ∃ (u : source.Hom C A) (v : source.Hom C B),
      CoversAll u.val ∧ CoversAll v.val ∧
      Related ((realize.map u).thenMap p) ((realize.map v).thenMap q) := by
  let m := Presents.canonical k.fibrant
  let l := Classified.restricted (PureSquare.readMap p) m
  let r := Classified.restricted (PureSquare.readMap q) m
  have i : InducesLabel m l p := rfl
  have j : InducesLabel m r q := rfl
  let s : SingleIndex.Chart (model X) := ⟨A.val,l,i.comparison e A.property⟩
  let t : SingleIndex.Chart (model X) := ⟨B.val,r,j.comparison f B.property⟩
  obtain ⟨U,a,b,h,g,w⟩ := SingleIndex.labelled_span m k z s t
  let C : source.Obj := ⟨U,h.recursive A.property⟩
  let u : Arrow C A := ⟨a,(C.property.upTo_iff_unital _ _).mpr h.unital⟩
  let v : Arrow C B := ⟨b,(C.property.upTo_iff_unital _ _).mpr g.unital⟩
  exact ⟨C,u,v,h,g,i.span k j h.unital g.unital w⟩

theorem covers_arrow (p : Transform (real A.val) (real B.val))
    (e : Realization.Pointwise p) :
    ∃ C : source.Obj, ∃ (u : source.Hom C A) (v : source.Hom C B),
      CoversAll u.val ∧ CoversAll v.val ∧
      Related ((realize.map u).thenMap p) (realize.map v) :=
  covers_cospan (is_complete B.val) B.property.truncated p (Transform.id _) e
    (fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩)

theorem dk_of_cover {u : source.Hom A B} (h : CoversAll u.val) : source.weak u :=
  u.property.weak.mpr (h.weak B.property.coherent)

theorem realizes_cospan (k : Outer.CompleteSegal X) (z : Rect.Multi.Top X)
    (p : Transform (real A.val) X) (q : Transform (real B.val) X)
    (e : Realization.Pointwise p) (f : Realization.Pointwise q) :
    ∃ C : source.Obj, ∃ (u : source.Hom C A) (v : source.Hom C B),
      source.weak u ∧ source.weak v ∧
      Related ((realize.map u).thenMap p) ((realize.map v).thenMap q) := by
  obtain ⟨C,u,v,h,g,t⟩ := covers_cospan k z p q e f
  exact ⟨C,u,v,dk_of_cover h,dk_of_cover g,t⟩

theorem realizes_arrow (p : Transform (real A.val) (real B.val))
    (e : Realization.Pointwise p) :
    ∃ C : source.Obj, ∃ (u : source.Hom C A) (v : source.Hom C B),
      source.weak u ∧ source.weak v ∧
      Related ((realize.map u).thenMap p) (realize.map v) :=
  realizes_cospan (is_complete B.val) B.property.truncated p (Transform.id _) e
    (fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩)

end
end WeakUnits.Cells.DefinitionSeven
