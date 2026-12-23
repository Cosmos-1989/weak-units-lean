module
public import WeakUnits.MatchingFaces

@[expose] public section

/-! # The middle presheaf is strict Segal on every pure shape -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Matching
open Pasting.Arc (atEnd Joins Covers Separates)
variable {a b c : (siteCat n).Obj}

variable {D E F : Data n}

theorem realize (k : Good D) (r : c ≠ (siteCat n).pt) (s : Inputs D c) :
    ∃ t : Pair D c, ∀ {a} (f : (siteCat n).hom a c) g, Pair.res f t = s.val f g := by
  obtain ⟨t⟩ := frame k r s
  have h := t.faces k r
  let p : InputPaths (marked D t.cells) (t.rim.post D.path) :=
    ⟨fun i => Classical.choose (t.coupled i),
      fun i => (Classical.choose_spec (t.coupled i)).1,
      fun i => (Classical.choose_spec (t.coupled i)).2,t.rim_ends h⟩
  obtain ⟨q,u,v,_⟩ := p.lift r k.segal
  have m : Joins (boundary D c) (t.rim.post D.path)
      (marked D t.cells 0) (marked D t.cells 1) :=
    ⟨q,u 0,u 1,Label.ext fun f e => v f ((skeleton f r).mp e)⟩
  exact ⟨⟨t.rim,t.cells,h,m⟩,fun f g => Pair.ext (t.base f g) (t.side f g)⟩

theorem separated (k : Good D) (r : c ≠ (siteCat n).pt) {u v : Pair D c}
    (h : ∀ {a} (f : (siteCat n).hom a c), ((system n).core c).has f →
      Pair.res f u = Pair.res f v) : u = v := by
  exact Pair.ext (Restricted.ext r k.lower fun f g => congrArg Pair.rim (h f g))
    fun j => (k.strict j c).separated fun f g => congrArg (fun t => t.cells j) (h f g)

/-- The two projections of the middle object are maps of strict Segal
presheaves. The gluing argument applies to every arity in one step. -/
theorem strict (k : Good D) : StrictSegal (system n) (middle D) := by
  intro c
  by_cases r : c = (siteCat n).pt
  · subst c
    have e : (system n).core (siteCat n).pt = full (yo (C := siteCat n) (siteCat n).pt) :=
      Part.ext fun {b} f => ⟨fun _ => trivial,fun _ => (system n).subglobe
        ((system n).spec (x := b) (z := (siteCat n).pt) f).2.1 (show (system n).globe (siteCat n).pt from trivial)⟩
    rw [e]
    exact .refl _ _
  apply bij_unique
  · intro u v e
    exact separated k r fun f g => Label.at_eq e f g
  intro s
  obtain ⟨u,h⟩ := realize k r s
  exact ⟨u,Label.ext h⟩

end Matching

end
end WeakUnits.Theta.Positive.PureSite
