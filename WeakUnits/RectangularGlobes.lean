module
public import WeakUnits.PositiveAgreement
public import WeakUnits.RowSegments

@[expose] public section

/-! # All eight globe boundary maps occur in the four-fold semisimplicial restriction -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

namespace Rect
variable {D : Cat} {V : Wide D} {W : Wide C}

open Rewriting.Computad Rewriting.Computad.Ambient Rewriting.Construction.Representative

def obj₀ : (product 4).Obj := (0,0,0,0,())
def obj₁ : (product 4).Obj := (1,0,0,0,())
def obj₂ : (product 4).Obj := (1,1,0,0,())
def obj₃ : (product 4).Obj := (1,1,1,0,())
def obj₄ : (product 4).Obj := (1,1,1,1,())

def pick (e : Bool) : Arrow 0 1 := Arrow.pick (if e then 1 else 0)
theorem pick_inj (e : Bool) : Increasing (pick e) :=
  Increasing.of_hits fun i => Fin.elim0 i

def side₁ (e : Bool) : (product 4).hom obj₀ obj₁ := (pick e,Arrow.ident 0,Arrow.ident 0,Arrow.ident 0,())
def side₂ (e : Bool) : (product 4).hom obj₁ obj₂ := (Arrow.ident 1,pick e,Arrow.ident 0,Arrow.ident 0,())
def side₃ (e : Bool) : (product 4).hom obj₂ obj₃ := (Arrow.ident 1,Arrow.ident 1,pick e,Arrow.ident 0,())
def side₄ (e : Bool) : (product 4).hom obj₃ obj₄ := (Arrow.ident 1,Arrow.ident 1,Arrow.ident 1,pick e,())

theorem allowed₁ (e) : (axes 4).has (side₁ e) :=
  ⟨pick_inj _,Increasing.ident _,Increasing.ident _,Increasing.ident _,trivial⟩
theorem allowed₂ (e) : (axes 4).has (side₂ e) :=
  ⟨Increasing.ident _,pick_inj _,Increasing.ident _,Increasing.ident _,trivial⟩
theorem allowed₃ (e) : (axes 4).has (side₃ e) :=
  ⟨Increasing.ident _,Increasing.ident _,pick_inj _,Increasing.ident _,trivial⟩
theorem allowed₄ (e) : (axes 4).has (side₄ e) :=
  ⟨Increasing.ident _,Increasing.ident _,Increasing.ident _,pick_inj _,trivial⟩

theorem maps₁ (e) : (rho 4).map (side₁ e) = faces₁.face e := by
  cases e <;> exact point_one rfl

theorem maps₂ (e) : (rho 4).map (side₂ e) = faces₂.face e := by
  cases e <;> exact Hom.ext rfl (fun _ _ _ _ => point_one rfl)

theorem maps₃ (e) : (rho 4).map (side₃ e) = faces₃.face e := by
  cases e <;> exact Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ => point_one rfl))

theorem maps₄ (e) : (rho 4).map (side₄ e) = (topRim 3).face e := by
  cases e <;> exact Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ =>
    Hom.ext rfl (fun _ _ _ _ => point_one rfl)))

end Rect
end Positive
end WeakUnits.Theta
