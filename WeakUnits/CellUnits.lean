module
public import WeakUnits.CellEquivalence

@[expose] public section

/-! # The unit test on raw cells and the action on the marked nerve -/

namespace WeakUnits.Cells.Native.Tower.Coord
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf ClassOf Related atoms down)
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {a : B}

variable {A : Layer S} {h : d < w} {R : Tower w S n} {U : Tower w A.next n}

def UnitCell (h : d < w) (U : Tower w A.next n) {a : B} {x : A.X a}
    (q : Cells.Hom U.layer x x) : Prop :=
  Acts U.layer ⟨d,h⟩ rfl (equivalent U) q

def vertexCover (U : Tower w A.next n) : (Labels.reflCover A).next.Cover (atoms U.system) where
  src := U.layer
  val _ := name U
  mult p x y := (named_product p x y).symm
  onto _ t := ⟨read U t,name_read t⟩

theorem acts_iff (h : d < w) (r : U.Recursive) {x : A.X a} (q : Cells.Hom U.layer x x) :
    Acts (atoms U.system) ⟨d,h⟩ rfl (ClassOf U.marks) (x := x) (name U q) ↔ UnitCell h U q :=
  (FaceMap.Cover.acts ⟨d,h⟩ rfl (Labels.reflCover A) (vertexCover U)
    (R := equivalent U) (R' := ClassOf U.marks)
    (fun a u v => (classes r a u v).symm) x q).symm

theorem unit_iff (r : (step h A U).Recursive) {x : A.X a} (q : Cells.Hom U.layer x x) :
    UnitAt r (x := x) (name U q) ↔ UnitCell h U q :=
  (r.weak _).trans (acts_iff h r.tail q)

theorem all_units (r : (step h A U).Recursive) (a : B) (x : A.X a) :
    ∃ q : Cells.Hom U.layer x x, UnitCell h U q := by
  obtain ⟨q,u⟩ := r.admits.units a x
  refine ⟨read U q,(unit_iff r _).mp ?_⟩
  rw [name_read]
  exact u

end
end WeakUnits.Cells.Native.Tower.Coord
