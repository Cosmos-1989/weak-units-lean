module
public import WeakUnits.ChosenComparisonTheorem
public import WeakUnits.RelativeCylinder

@[expose] public section

/-! # Extending a homotopy on any subspace of a large simplicial space -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D E : Relative.{1,0}} {X Y Z : Space.{1} 1}
namespace Vertices

theorem extend {u : Hom X Y} (m : Mono u) (d : Fibrant Z)
    (f : Hom Y Z) (b : Hom (cylinder X) Z) (e : u.comp f = evaluate b 0) :
    ∃ v : Hom (cylinder Y) Z, evaluate v 0 = f ∧ (cyl u).comp v = b := by
  let h : Data Y (endMap Z) 0 := ⟨f,endMap _,rfl⟩
  have p : (h.pull (incl (range u))).Fits ((cyl m.decode).comp b) := by
    refine ⟨?_,rfl⟩
    exact (congrArg (Hom.comp m.decode) e.symm).trans
      (congrArg (fun w => Hom.comp w f) m.onto)
  obtain ⟨v,r,t⟩ := h.solve _ p (FibreMap.large d _ _)
  refine ⟨v,r.1,Hom.ext ?_⟩
  rintro p k ⟨a,x⟩
  exact (app_eq t (a,⟨u.app x,x,rfl⟩)).trans
    (congrArg (fun z => b.app (a,z)) (m.origin x))

theorem insert_mono (C : Relative.{1,0}) : Mono (CSS.insert C) := by
  intro p k x y e
  exact Tree.seed.inj (congrArg Subtype.val e)

theorem localized_mono (d : Ids C) : Mono (localize d) :=
  fun p k _ _ h => mono_include d p k (insert_mono C p k h)

end Vertices
end
end WeakUnits.Rezk.Kan.MG
