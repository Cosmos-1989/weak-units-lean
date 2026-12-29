module
public import WeakUnits.ProperFaceOrder
public import WeakUnits.PartAsObject
public import WeakUnits.SimplicialLevels
public import WeakUnits.DiscreteKan

@[expose] public section

/-! # Initial supporting faces for both the representables and their cores -/
namespace WeakUnits.Theta.Support
open Site Ordinary Bar
open Pasting (Simp Map Arrow)
noncomputable section
namespace Boundary
variable {C : Cat} {S : Support C} {x y z : C.Obj}

variable (D : Cover S z)

def tag (p : (elements D x).Obj) : D.total.asPre.obj x :=
  ⟨_,(D.test p.1 p.2.val).mp p.2.property⟩

theorem same {p q : (elements D x).Obj} (d : (elements D x).Hom p q) :
    tag D p = tag D q := by
  have e : C.mul p.2.val d.val.val = q.2.val := congrArg Subtype.val d.property
  apply Subtype.ext
  change C.mul p.2.val p.1.inc = C.mul q.2.val q.1.inc
  rw [← e, C.assoc, d.val.property]

def smallest (a : D.total.asPre.obj x) : Face S z :=
  ⟨_,S.embed a.val,(S.spec _).2.1,D.below _ a.property⟩

def origin (a : D.total.asPre.obj x) : (elements D x).Obj :=
  ⟨smallest D a,S.principal a.val,(D.test (smallest D a) _).mpr (by
    change D.total.has (C.mul _ (S.embed a.val))
    rw [(S.spec a.val).2.2]
    exact a.property)⟩

theorem tag_origin (a : D.total.asPre.obj x) : tag D (origin D a) = a :=
  Subtype.ext (S.spec a.val).2.2

theorem initial (p : (elements D x).Obj) (a : D.total.asPre.obj x) (e : tag D p = a) :
    ∃ d : (elements D x).Hom (origin D a) p, ∀ f, f = d := by
  obtain ⟨i,_,h,g,_⟩ := S.least (S.spec a.val).1 (S.spec a.val).2.1 p.1.inert
    (f := p.2.val) ((S.spec a.val).2.2.trans (congrArg Subtype.val e.symm))
  exact ⟨⟨⟨i,g⟩,Subtype.ext h⟩,fun f => Subtype.ext (thin _ _)⟩

def levels (x : C.Obj) : Bar.System where
  cat _ := elements D x
  act _ := Bar.ident _
  unit _ := rfl
  comp _ _ := rfl

def labels (x : C.Obj) : Bar.Augment (levels D x) (Pasting.discrete (D.total.asPre.obj x)) where
  label := tag D
  same := same D
  natural _ _ := rfl

def splitting (x : C.Obj) : (labels D x).Split where
  base := origin D
  over := tag_origin D
  natural _ _ := rfl
  initial p := initial D p _ rfl

def contract (x : C.Obj) : Pasting.Contraction (labels D x).project :=
  (splitting D x).contraction

end Boundary
end
end WeakUnits.Theta.Support
