module
public import WeakUnits.DiagramFrames

@[expose] public section

/-! # The outer frame of actual punctured presentations -/
namespace WeakUnits.Cells.Native.RootGraph
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
open Theta.Positive Theta.Positive.Rect Theta.Collapse
open Family.Mark Native.String
variable {B T : Type} {n d : Nat} {S : Signature B d}
    {i j : Fin 4} {a b c : B} {A : Layer S} {E : T → T → Type}
noncomputable section

open Theta.Positive.PureSite
namespace Punctured
variable {Y : SetPre (siteCat n)}

abbrev All (Y : SetPre (siteCat n)) := Σ p : PureSite.Term.Cell Y, PureSite.Term.Presentation p

abbrev Active (x y : All Y) :=
  {f : (siteCat n).hom x.2.src y.2.src //
    (system n).active f ∧ Y.res f y.2.label = x.2.label}

theorem total_eq {x y : All Y} (f : Active x y) : x.1 = y.1 :=
  x.2.value.symm.trans ((congrArg (PureSite.Term.total x.2.high) f.property.2.symm).trans
    ((PureSite.Term.total_res f.val f.property.1 x.2.high y.2.high y.2.label).trans y.2.value))

def chain {x y z : All Y} (f : Active x y) (g : Active y z) : Active x z :=
  ⟨_,(system n).active_mul f.property.1 g.property.1,
    (Y.comp f.val g.val _).symm.trans
      ((congrArg (Y.res f.val) g.property.2).trans f.property.2)⟩

def identity (x : All Y) : Active x x := ⟨_,(system n).active_id _,Y.ident _⟩

open Diagram
def top (N : System initial.{0} (site n)) :
    Frame N (Active (Y := pureNerve N)) where
  chain := chain
  read x := ⟨PUnit.unit,x.1⟩
  same f := congrArg (Sigma.mk PUnit.unit) (total_eq f)
  point c := False.elim c.side
  binary c := False.elim c.side
  joint {v} _ := False.elim v.side
  draw P k {_} x := ⟨_,present k x rfl⟩
  value _ _ {_} _ := rfl
  refine {_ _} _ _ f p h {_} _ := ⟨⟨f,p⟩,h,rfl⟩
  lower {_} _ {_ _ _ _} p := False.elim p
  cover := by
    rintro ⟨p,x,k,l,z,e⟩
    right
    cases x with
    | none => exact (k trivial).elim
    | some x =>
      change total N (asProfile k) (a := PUnit.unit) z = p at e
      subst p
      exact ⟨asProfile k,l,PUnit.unit,z,⟨identity _⟩⟩

end Punctured

end
end WeakUnits.Cells.Native.RootGraph
