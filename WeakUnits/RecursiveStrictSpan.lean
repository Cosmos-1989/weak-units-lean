module
public import WeakUnits.CoverRecursive
public import WeakUnits.RecursiveSection

@[expose] public section

/-! # Comparison in the recursive relative category -/
namespace WeakUnits.Theta.Indexed
open Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
noncomputable section
variable {J : Category.{0,0}} {a b c : J.Obj}

variable {D E : J.Obj → Four.{0}} {F : StrictAction D} {G : StrictAction E}
    {R : Target J (siteCat 4)} {B : Sides R}

structure InSource (F : StrictAction D) : Prop where
  recursive : ∀ a, Recursive (D a)
  unital : ∀ {a b} (f : J.Hom a b), StrictMap.Unital (F.res f)

namespace Projection
variable (t : Projection F G) (s : ∀ a, CoversAll (t.val a))

include s in
theorem source (v : InSource G) : InSource F where
  recursive a := (s a).recursive (v.recursive a)
  unital := by
    intro a b f
    apply (s a).reflects
    rw [t.natural f]
    exact StrictMap.unital_seq (s b).unital (v.unital f)

end Projection

/-- Both maps lie in the recursive source. No unit needs to be selected
    compatibly with changes of the index. -/
structure MarkedSpan (B : Sides R) where
  obj : J.Obj → Four.{0}
  action : StrictAction obj
  middle : InSource action
  span : Span B action
  covers : ∀ j a, CoversAll ((span.leg j).val a)

namespace MarkedSpan
variable (p : MarkedSpan B)

theorem dk (v : ∀ j, InSource (B.side j)) (j a) :
    Recursive.DK (p.covers j a).unital :=
  (p.covers j a).dk ((v j).recursive a)

theorem respects (v : ∀ j, InSource (B.side j)) (j a) :
    Recursive.PreservesUnits (p.middle.recursive a) ((v j).recursive a) ((p.span.leg j).val a) :=
  (p.covers j a).preserves ((v j).recursive a)

def construct (H : Common R) (c : B.Comparison) (v : ∀ j, InSource (B.side j)) :
    MarkedSpan B :=
  let p := PairedTower.build B H c.middle
  let g := p.both H
  let q := p.projections H c
  ⟨p.total H,p.all H,(g.leg 0).source (fun a => q a 0) (v 0),g,fun j a => q a j⟩

theorem comparison (H : Common R) (c : B.Comparison) (v : ∀ j, InSource (B.side j)) :
    ∃ p : MarkedSpan B, ∀ j a, Recursive.DK (p.covers j a).unital :=
  ⟨construct H c v,fun j a => (construct H c v).dk v j a⟩

end MarkedSpan

end
end WeakUnits.Theta.Indexed
