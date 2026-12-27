module
public import WeakUnits.GlobeFamilies
public import WeakUnits.SubsiteDerived

@[expose] public section

/-! # Compatible globe assignments as an ordinary limit on the incidence category -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}
variable {R : Faces W} {g b : C.Obj} {S : Shape C}
open Boundary (SpaceEdge)

namespace Faces
open Augmented (inside disc)

def forget (R : Faces W) : Index (inside R.system) W where
  obj x := x
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep k := R.mem _ k

def disks (R : Faces W) := disc R.system R.origin
def view (R : Faces W) (P : Space W) := P.pull R.forget
def values (R : Faces W) (P : Space W) := (R.view P).pull R.disks.root

def order (R : Faces W) (P : Space W) (x : C.Obj) :
    Pasting.SimpIso (Assignment.data R P x) (Subsite.family (R.values P) x) where
  to :=
    { app t :=
        { val a := t.val a.src.property a.arrow a.pos
          compat := fun {a b} f => (t.compat b.src.property a.src.property
            f.leg b.arrow f.mem b.pos).trans (t.at_eq f.comm) }
      natural _ _ := rfl }
  inv :=
    { app t :=
        { val := fun {g} l f k => t.val ⟨⟨g,l⟩,f,k⟩
          compat := fun {g b} l k p f u v => t.compat
            (a := ⟨⟨b,k⟩,C.mul p f,R.system.inert_mul u v⟩)
            (b := ⟨⟨g,l⟩,f,v⟩) ⟨p,u,rfl⟩ }
      natural _ _ := rfl }
  left _ := rfl
  right _ := rfl

/-- The indexing category has one object for every inert globe in x.
The arrows are inert factorizations over x. -/
def incidence (R : Faces W) (x : C.Obj) := Slice.cat R.disks.root x

def cone (R : Faces W) (P : Space W) := Ran.unit R.disks.root (R.view P)

theorem order_read (R : Faces W) (P : Space W) (x : C.Obj) :
    (Assignment.read R P x).thenMap (R.order P x).to =
      (Subsite.strict R.disks (R.view P)).val x := rfl

theorem iff_cone (k : Fibrant (R.values P)) :
    HEquiv (Assignment.read R P x) ↔ HEquiv ((R.cone P).val x) := by
  have w := HEquiv.of_iso (R.order P x)
  rw [cone,← Subsite.strict_iff k,← order_read]
  exact ⟨fun h => h.comp w,HEquiv.cancel_right w⟩

end Faces

end Globes
end
end WeakUnits.Theta.Positive
