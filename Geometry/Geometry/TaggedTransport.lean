module
public import Geometry.TaggedCover

@[expose] public section

/-! # Every continuous lift obeys the same transport on discrete tags -/
namespace WeakUnits.Geometry.Holonomy
open CategoryTheory Opposite SSet Convexity
open scoped Simplicial unitInterval
open Pasting
open Pasting.Arc (atEnd)
noncomputable section
namespace Tagged
variable {T : Type}

theorem path_tags {a b : T} {g : GroupOf T}
    (q : C(I,Bundle T)) (r : Path (mark 1) (mark g))
    (h : ∀ t : I, forget (q t) = proj (r t))
    (h₀ : q 0 = send (mark 1,⟨a⟩)) (h₁ : q 1 = send (mark 1,⟨b⟩)) :
    a = g b := by
  obtain ⟨l,e,j⟩ := quotient.isCoveringMap.exists_path_lifts q (mark 1,⟨a⟩) h₀
  have v : (fun t : I => (l t).1) = r := by
    apply cover.eq_of_comp_eq (continuous_fst.comp l.continuous) r.continuous _ 0
    · exact (congrArg Prod.fst j).trans r.source.symm
    · exact funext fun t => (congrArg forget (congrFun e t)).trans (h t)
  have w := TotallyDisconnectedSpace.eq_of_continuous (fun t => (l t).2)
    (continuous_snd.comp l.continuous) 1 0
  have t : (l 0).2 = (⟨a⟩ : Tag T) := congrArg Prod.snd j
  have u : l 1 = (mark g,⟨a⟩) :=
    Prod.ext ((congrFun v 1).trans r.target) (w.trans t)
  exact tags.mp ((congrArg send u.symm).trans ((congrFun e 1).trans h₁))

end Tagged
end
end WeakUnits.Geometry.Holonomy
