module
public import WeakUnits.SupportEvaluation

@[expose] public section

/-! # Bounded presentations of the two generated subpresheaves -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace Bounded
open Pasting.Restriction
variable {A B : Pre C} {b : Bool}
open Positive.Entire.Generated

/-- All choices of a subset of the indexing type, and all relations on
the corresponding generators, form one small type. -/
structure Bound (C : Cat) (S : Type) where
  used : S → Prop
  pres : Positive.Entire.Generated.Presentation C {s // used s}

abbrev Bound.obj {S : Type} (p : Bound C S) := p.pres.obj

abbrev Names (J : I → Test C) (A B : Pre C) (b : Bool) :=
  Σ x n, Expr J A B b x n

namespace Data
variable (d : Data J A B X Y)

def selected (b : Bool) (t : Names J A B b) : Prop :=
  ∃ v, d.eval t.2.2 = some (.old v)

def request (b : Bool) (t : {s // d.selected b s}) : Request (pairObj X Y b) :=
  ⟨t.val.1,t.val.2.1,t.property.choose⟩

def code (b : Bool) : Bound C (Names J A B b) :=
  ⟨d.selected b,image (d.request b)⟩

def incl (b : Bool) : Transform (d.code b).obj (pairObj X Y b) := embed (d.request b)

theorem monic (b : Bool) : Mono (d.incl b) := Positive.Entire.Generated.mono _

theorem include_value {v : ((pairObj X Y b).obj x).obj n} (h : d.Contains b v) :
    ∃ t, ((d.incl b).val x).app t = v := by
  obtain ⟨r,g⟩ := h
  let e : {s // d.selected b s} := ⟨⟨x,n,r⟩,v,g⟩
  have z : e.property.choose = v := Raw.old.inj (Option.some.inj
    (e.property.choose_spec.symm.trans g))
  obtain ⟨t,w⟩ := hit (d.request b) e
  exact ⟨t,w.trans z⟩

theorem included (t : ((d.code b).obj.obj x).obj n) :
    d.Contains b (((d.incl b).val x).app t) := by
  refine Quot.inductionOn t ?_
  intro a
  exact d.horizontal a.leg (d.vertical a.index ⟨a.letter.val.2.2,a.letter.property.choose_spec⟩)

end Data

end Bounded
end
end WeakUnits.Theta
