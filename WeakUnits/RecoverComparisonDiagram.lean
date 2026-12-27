module
public import WeakUnits.SpanOfPureLabels

@[expose] public section

/-! # Representing the prescribed labels of an entire diagram -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
open FourNerve
open Rewriting.Construction.Representative (W₄)
variable {J : Category.{0,0}} {X : CompleteDiagram J}
    {R : Target (opposite J) (siteCat 4)} {H : Common R}
    {D : (opposite J).Obj → Four.{0}} {F : StrictAction D}

namespace CompleteDiagram.Comparison
variable (s : Comparison X H)

theorem over {a d : J.Obj} (f : J.Hom a d) :
    Over (s.present a) (s.present d) (X.arrow f) (R.res f) := by
  have h : (pureMap (X.arrow f)).thenMap (s.present d).compare =
      (s.present a).compare.thenMap (R.res f) :=
    Transform.ext fun _ _ t => s.arrow.natural f t
  exact congrArg (fun v => ((restrictPure (X.source a)).maps (R.obj d)).cls v.plain) h

def arrows : PresentedArrows R where
  model := X.source
  complete a := (X.obj a).property.1
  top a := (X.obj a).property.2
  present := s.present
  lifts f := ⟨X.arrow f,s.over f⟩

variable (b : Labelled F R) (c : ∀ a, ComponentComparison (b.mark a))

def recognized (s : Comparison X H) (c : ∀ a, ComponentComparison (b.mark a)) :
    ModelDiagram J := ModelDiagram.assemble (s.arrows.source b c)

def realizeLabels (s : Comparison X H) (c : ∀ a, ComponentComparison (b.mark a)) :
    HomotopyChange (P := W₄) (s.recognized b c).realized X where
  val := s.arrows.mapAt b c
  equiv := s.arrows.realizes b c
  natural f := s.arrows.natural b c f (s.over f)

include s c in
theorem recover :
    ∃ p : HomotopyChange (P := W₄) (s.recognized b c).realized X,
      (∀ a, InducesLabel (s.present a) (b.mark a) (p.val a)) ∧
      (∀ q : HomotopyChange (P := W₄) (s.recognized b c).realized X,
        (∀ a, InducesLabel (s.present a) (b.mark a) (q.val a)) →
          ∀ a, Related (p.val a) (q.val a)) ∧
      ∀ {a d : J.Obj} (f : J.Hom a d),
        StrictMap.Weak (F.res f) ↔ Realization.Pointwise (X.arrow f) :=
  ⟨s.realizeLabels b c,s.arrows.induces b c,
    fun _ h a => InducesLabel.unique (X.obj a).property.1 (s.arrows.induces b c a) (h a),
    fun f => s.arrows.weak_iff b c f (s.over f)⟩

end CompleteDiagram.Comparison

end
end WeakUnits.Theta.Indexed
