module
public import WeakUnits.SmallClosureTerms

@[expose] public section

/-! # The small image of all evaluated terms -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}
variable {I : Type} {A : Space.{0} n} {J : I → Test n}
  {g : Hom A X} {h : ∀ i, Extends (J i).face X}
namespace Closure
variable (g : Hom A X) (h : ∀ i, Extends (J i).face X)

abbrev Domain (p : Shape n) (k : Nat) :=
  {t : Term A J p k // ∃ x, Evaluates g h t x}

def terms : Space.{0} n where
  pt := Domain g h
  res b s t := ⟨t.val.res b s,_,t.property.choose_spec.res b s⟩
  ident := by
    rintro p k ⟨t,d⟩
    apply Subtype.ext
    cases t with
    | seed a => exact congrArg Term.seed (A.ident a)
    | cell i input x => exact congrArg (Term.cell i input) ((J i).space.ident x)
  comp := by
    rintro _ _ _ _ _ _ b c s t ⟨u,d⟩
    apply Subtype.ext
    cases u with
    | seed a => exact congrArg Term.seed (A.comp b c s t a)
    | cell i input x => exact congrArg (Term.cell i input) ((J i).space.comp b c s t x)

def evaluate : Hom (terms g h) X where
  app t := t.property.choose
  nat b s t := Evaluates.unique ((terms g h).res b s t).property.choose_spec
    (t.property.choose_spec.res b s)

abbrev model := Image.space (evaluate g h)
abbrev inclusion := Image.map (evaluate g h)

theorem mono : Mono (inclusion g h) := Image.mono _

theorem codes (y : (model g h).pt p k) :
    ∃ t, Evaluates g h t ((inclusion g h).app y) :=
  Quotient.inductionOn y fun a => ⟨a.val,a.property.choose_spec⟩

theorem covers {t : Term A J p k} {x : X.pt p k} (e : Evaluates g h t x) :
    ∃ y, (inclusion g h).app y = x := by
  let a : Domain g h p k := ⟨t,x,e⟩
  exact ⟨Quotient.mk _ a,Evaluates.unique a.property.choose_spec e⟩

end Closure

end
end WeakUnits.Rezk.Kan.Basis
