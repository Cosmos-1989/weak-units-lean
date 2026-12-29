module
public import WeakUnits.ProperParts
public import WeakUnits.FreshElements
public import WeakUnits.BarContraction

@[expose] public section

/-! # The poset of proper embedded subpastings and its two diagrams -/
namespace WeakUnits.Theta.Support
open Site Ordinary Bar
open Pasting (Simp Map Arrow)
noncomputable section
namespace Boundary
variable {C : Cat} {S : Support C} {x y z : C.Obj}

structure Face (S : Support C) (z : C.Obj) where
  src : C.Obj
  inc : C.hom src z
  inert : S.inert inc
  small : S.size src < S.size z

def faces (S : Support C) (z : C.Obj) : Category.{0,0} where
  Obj := Face S z
  Hom p q := {f : C.hom p.src q.src // C.mul f q.inc = p.inc}
  one _ := ⟨_,C.left _⟩
  mul f g := ⟨_,(C.assoc _ _ _).trans
    ((congrArg (C.mul f.val) g.property).trans f.property)⟩
  left f := Subtype.ext (C.left f.val)
  right f := Subtype.ext (C.right f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)

variable {p q : Face S z}

theorem thin (f g : (faces S z).Hom p q) : f = g :=
  Subtype.ext (S.mono q.inert (f.property.trans g.property.symm))

theorem inert (f : (faces S z).Hom p q) : S.inert f.val :=
  S.inert_cancel q.inert (f.property.symm ▸ p.inert)

theorem antisymm (f : (faces S z).Hom p q) (g : (faces S z).Hom q p) : p = q := by
  obtain ⟨e,h⟩ := S.rigid (inert f) (Nat.le_antisymm (S.le (inert f)) (S.le (inert g)))
  cases p
  cases q
  cases e
  have r := f.property
  rw [eq_of_heq h, C.left] at r
  cases r
  rfl

theorem supported (p : Face S z) (a : C.hom x p.src) :
    (S.proper z).has (C.mul a p.inc) := by
  change S.size (S.image _) < _
  rw [(S.post_inert a p.inert).1]
  exact Nat.lt_of_le_of_lt (S.image_le a) p.small

/-- The parts on faces are the inverse images of one part on the ambient shape. -/
structure Cover (S : Support C) (z : C.Obj) where
  total : Part (yo (C := C) z)
  piece : ∀ t, Part (yo (C := C) t)
  below : Below total (S.proper z)
  test : ∀ {x} (p : Face S z) (a : C.hom x p.src),
    (piece p.src).has a ↔ total.has (C.mul a p.inc)

def allFaces (S : Support C) (z : C.Obj) : Cover S z where
  total := S.proper z
  piece _ := full _
  below _ h := h
  test p a := ⟨fun _ => supported p a,fun _ => trivial⟩

def faceCores (ng : ¬ S.globe z) : Cover S z where
  total := S.core z
  piece := S.core
  below := S.core_below ng
  test p a := by
    change S.globe (S.image a) ↔ S.globe (S.image (C.mul a p.inc))
    rw [(S.post_inert a p.inert).1]

variable (D : Cover S z)

theorem forward (f : (faces S z).Hom p q) {a : C.hom x p.src}
    (h : (D.piece p.src).has a) : (D.piece q.src).has (C.mul a f.val) := by
  apply (D.test q _).mpr
  rw [C.assoc, f.property]
  exact (D.test p _).mp h

def diagram (x : C.Obj) : Diagram.Points (faces S z) where
  obj p := {a : C.hom x p.src // (D.piece p.src).has a}
  act f a := ⟨_,forward D f a.property⟩
  one a := Subtype.ext (C.right a.val)
  mul f g a := Subtype.ext (C.assoc a.val f.val g.val).symm

abbrev elements (x : C.Obj) := (diagram D x).elements

end Boundary
end
end WeakUnits.Theta.Support
