module
public import WeakUnits.GeneratorClasses

@[expose] public section

/-! # Reading a path class test on the edge of a relative extension -/
namespace WeakUnits.Theta
open Pasting (Simp Map Arrow)
open Pasting.Arc (atEnd)
noncomputable section

namespace Indexed
variable {X Y : Simp} {p : Map X Y} {e : Fin 2 → X.obj 0} {g : Y.obj 1}

def underlying (u : (Extensions p e g).obj 0) := u.val.app (Arrow.ident 1,Arrow.drop 1)

theorem read_point (t : X.obj 1) (s : ∀ j, atEnd t j = e j) (h : p.app t = g) :
    underlying (Site.PathRestriction.point t s h) = t :=
  X.ident t

theorem underlying_inj : Function.Injective (underlying (p := p) (e := e) (g := g)) := by
  intro u v h
  apply Subtype.ext
  apply Map.ext
  rintro m ⟨a,b⟩
  have r : b = Arrow.drop m := Arrow.ext fun i k => Nat.eq_zero_of_le_zero (b.bound i k)
  cases r
  exact (u.val.natural a (Arrow.ident 1,Arrow.drop 1)).trans
    ((congrArg (X.act a) h).trans (v.val.natural a (Arrow.ident 1,Arrow.drop 1)).symm)

/-- The listed edges meet every component of the relative path space. -/
def Hits (p : Map X Y) (e : Fin 2 → X.obj 0) (g : Y.obj 1) {D : Type} (r : D → X.obj 1) :=
  ∀ t : (Extensions p e g).obj 0, ∃ (a : D) (s : (Extensions p e g).obj 0),
    underlying s = r a ∧ (Extensions p e g).cls s = (Extensions p e g).cls t

end Indexed

end
end WeakUnits.Theta
