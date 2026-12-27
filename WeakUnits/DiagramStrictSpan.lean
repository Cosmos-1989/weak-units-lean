module
public import WeakUnits.RecursiveStrictSpan

@[expose] public section

/-! # Strict natural transformations of diagrams valued in the relative source -/
namespace WeakUnits.Theta.Indexed
open Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
noncomputable section
variable {J : Category.{0,0}} {a b c : J.Obj}

def opposite (J : Category.{0,0}) : Category.{0,0} where
  Obj := J.Obj
  Hom x y := J.Hom y x
  one := J.one
  mul f g := J.mul g f
  left := J.right
  right := J.left
  assoc f g h := (J.assoc h g f).symm

structure WeakChange {C : Relative.{1,0}} (X Y : Ordinary.Fun J C.toCategory) where
  val : ∀ a, C.Hom (X.obj a) (Y.obj a)
  weak : ∀ a, C.weak (val a)
  natural : ∀ {a b} (f : J.Hom a b), C.mul (X.map f) (val b) = C.mul (val a) (Y.map f)

abbrev ModelDiagram (J : Category.{0,0}) := Ordinary.Fun J withHoms.toCategory

namespace ModelDiagram
variable (X : ModelDiagram J)

def underlying (X : ModelDiagram J) (a : (opposite J).Obj) : Four.{0} := (X.obj a).val.val

def strict : StrictAction (underlying X) where
  res f := (X.map f).val
  one a := congrArg Subtype.val (X.one a)
  mul f g := congrArg Subtype.val (X.mul g f)

theorem source : InSource X.strict :=
  ⟨fun a => recursive_source (X.obj a),fun f => (X.map f).property⟩

variable {D : (opposite J).Obj → Four.{0}} {M : StrictAction D}

def assemble (m : InSource M) : ModelDiagram J where
  obj a := ⟨⟨D a,(m.recursive a).coherent⟩,(m.recursive a).comparisons⟩
  map f := ⟨M.res f,m.unital f⟩
  one a := Subtype.ext (M.one a)
  mul f g := Subtype.ext (M.mul g f)

def transformation (m : InSource M) (t : Projection M X.strict) (l : ∀ a, CoversAll (t.val a)) :
    WeakChange (C := withHoms) (assemble m) X where
  val a := ⟨t.val a,(l a).unital⟩
  weak a := (l a).weak (X.obj a).val.property
  natural f := Subtype.ext (t.natural f)

variable (A : Fin 2 → ModelDiagram J) {R : Target (opposite J) (siteCat 4)}
    (u : ∀ j, Labelled (A j).strict R)

def sides : Sides R := ⟨fun j => (A j).underlying,fun j => (A j).strict,u⟩

/-- Proposition 12.3 for small indexing categories. Both the functors
    and the natural transformations take values in the relative category
    used by realization and its section. -/
theorem span (H : Common R) (c : (sides A u).Comparison) :
    ∃ M : ModelDiagram J, ∀ j, Nonempty (WeakChange (C := withHoms) M (A j)) :=
  let p := MarkedSpan.construct H c (fun j => (A j).source)
  ⟨assemble p.middle,fun j => ⟨transformation (A j) p.middle (p.span.leg j) (p.covers j)⟩⟩

end ModelDiagram

end
end WeakUnits.Theta.Indexed
