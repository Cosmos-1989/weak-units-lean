module
public import WeakUnits.ZeroRealization

@[expose] public section

/-! # Components of the whole category of complete truncated theta-zero spaces -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
open Rezk.Kan
open Ordinary (Relative RelFun)
open Tamsamani.Zero (Bij)
noncomputable section
namespace Ground
variable {A B D : Model 0}

open Ordinary (Change Zigzag DiagramInverses LocalizedInverses)
open Pasting (HEquiv)
abbrev Spaces := (truncated 0).source

abbrev points (X : Spaces.Obj) := X.val.obj ()

theorem bijective {S T : Pasting.Simp} {p : Pasting.Map S T} (e : HEquiv p) :
    Bij p.components := by
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    obtain ⟨b,rfl⟩ := Quotient.exists_rep y
    exact e.one (x := a) (y := b) h
  intro y
  obtain ⟨t,rfl⟩ := Quotient.exists_rep y
  obtain ⟨s,h⟩ := e.onto t
  exact ⟨S.cls s,h⟩

def components : RelFun Spaces Tamsamani.Zero.sets.{0} where
  obj X := (points X).components
  map f := (f.val ()).components
  one X := funext fun x => by obtain ⟨a,rfl⟩ := Quotient.exists_rep x; rfl
  mul f g := funext fun x => by obtain ⟨a,rfl⟩ := Quotient.exists_rep x; rfl
  weak _ h := bijective (h ())

abbrev choose := components.follow embed

def projection (X : Spaces.Obj) : Transform X.val (display (choose.obj X)).obj where
  val t := by cases t; exact (points X).quotient
  natural := by
    rintro ⟨⟩ ⟨⟩ m ⟨⟩ x
    have z := X.val.ident x
    exact congrArg ((points X).quotient.app (m := m)) z

def project : Change (.identity Spaces) (choose.follow realization) where
  val := projection
  weak X := by
    rintro ⟨⟩
    exact HEquiv.of_trivial (f := (points X).quotient) X.property.2
  natural := by
    intro X Y f
    apply Transform.ext
    rintro ⟨⟩ m t
    exact (f.val ()).quotient_natural t

end Ground
end
end WeakUnits.Cells.Native.Globular
