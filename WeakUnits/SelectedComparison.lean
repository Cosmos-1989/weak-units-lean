module
public import WeakUnits.StrictRecognitionData
public import WeakUnits.SelectedTriangles
public import WeakUnits.IteratedCompleteness

@[expose] public section

/-! # Four successive labellings of the selected strict representative -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)
abbrev T₁ (X : Pre (theta 4)) := under (C := theta 3) X
abbrev T₂ (X : Pre (theta 4)) := under (C := theta 2) (T₁ X)
abbrev T₃ (X : Pre (theta 4)) := under (C := theta 1) (T₂ X)

abbrev E₀ (X : Pre (theta 4)) := closed (site 4) X
abbrev E₁ (X : Pre (theta 4)) := suspended (W := site 3) (E₀ X)
abbrev E₂ (X : Pre (theta 4)) := suspended (W := site 2) (E₁ X)
abbrev E₃ (X : Pre (theta 4)) := suspended (W := site 1) (E₂ X)

def val₀ : Family.Values U.D.good₀ X where
  val {_ x} t ht := (U.labelling.val x).app (m := 0) ⟨t,ht⟩
  natural f k t ht := U.labelling.natural f k (n := 0) ⟨t,ht⟩

def val₁ : Family.Values U.D.good₁ (T₁ X) :=
  U.D.select₀.down U.D.good₁ (by decide) U.val₀

def val₂ : Family.Values U.D.good₂ (T₂ X) :=
  U.D.select₁.down U.D.good₂ (by decide) U.val₁

def val₃ : Family.Values U.D.good₃ (T₃ X) :=
  U.D.select₂.down U.D.good₃ (by decide) U.val₂

def select₄ : Mark U.D.top U.model.four :=
  ⟨id,fun _ _ _ e => e,fun _ _ _ => rfl⟩

theorem mem₁ {a} (t : U.model.one.X a) :
    U.D.good₁.has (a := a) (x := (theta 3).pt) (U.D.select₁.val t) :=
  U.D.select₁.point U.D.good₂ (by decide) t

theorem mem₂ {a} (t : U.model.two.X a) :
    U.D.good₂.has (a := a) (x := (theta 2).pt) (U.D.select₂.val t) :=
  U.D.select₂.point U.D.good₃ (by decide) t

theorem mem₃ {a} (t : U.model.three.X a) :
    U.D.good₃.has (a := a) (x := (theta 1).pt) (U.D.select₃.val t) :=
  U.D.select₃.point U.D.good₄ (by decide) t

theorem mem₄ {a} (t : U.model.four.X a) :
    U.D.good₄.has (a := a) (x := (theta 0).pt) (U.select₄.val t) :=
  trivial

end
end Representative
end WeakUnits.Rewriting.Construction
