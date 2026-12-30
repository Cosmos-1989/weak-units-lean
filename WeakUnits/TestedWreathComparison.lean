module
public import WeakUnits.TestedSegalPairs
public import WeakUnits.RealizationCorollary
public import WeakUnits.ThetaPresentation

@[expose] public section

/-! # The two main comparisons in arbitrary tested complete Segal models -/
namespace WeakUnits.Theta.Direct.Tested
open Cells.Algebraic
open Tamsamani (Space)
open Tamsamani.Recursive.Essential (tupleSets)
open Ordinary (RelFun)
open Rezk.Kan Rezk.Kan.MG Rezk.Kan.MG.Universal
open Grid
noncomputable section
variable {A B Z : Space.{1} 1}
    {i : Tamsamani.Hom (ordinary source) A} {j : Tamsamani.Hom (ordinary (spaces 4)) B}
    {k : Tamsamani.Hom (ordinary (tupleSets.{0} 4)) Z}
    {F : RelFun source (spaces 4)} {G : RelFun (spaces 4) source}

theorem theorem_1_2 (h : Presentation F G) (u : Localizes i) (v : Localizes j) :
    Nonempty (LiftPair F G i j) :=
  lift_pair h.2.2.2.1 u v

theorem sets (v : Localizes j) (w : Localizes k) :
    Nonempty (LiftPair (toSets 4) (fromSets 4) j k) :=
  lift_pair (theta_sets 4).diagrams v w

/-- Fix the three localization models arbitrarily. The two chosen lifts
give a comparison for the corollary by composition. All direct lifts
agree with this one up to homotopy, in both directions. -/
theorem corollary_15_2 (h : Presentation F G) (u : Localizes i) (v : Localizes j)
    (w : Localizes k) :
    ∃ (p : LiftPair F G i j) (q : LiftPair (toSets 4) (fromSets 4) j k),
      (∃ r : LiftPair (tuples F) (sectionOf G) i k,
        r.f = p.f.comp q.f ∧ r.g = q.g.comp p.g) ∧
      ∀ r : LiftPair (tuples F) (sectionOf G) i k,
        Homotopic r.f (p.f.comp q.f) ∧ Homotopic r.g (q.g.comp p.g) := by
  obtain ⟨p⟩ := theorem_1_2 h u v
  obtain ⟨q⟩ := sets v w
  exact ⟨p,q,⟨p.comp q,rfl,rfl⟩,fun r => r.agreement (p.comp q) u w⟩

theorem joint :
    ∃ (A B Z : Space.{1} 1)
      (i : Tamsamani.Hom (ordinary source) A) (j : Tamsamani.Hom (ordinary (spaces 4)) B)
      (k : Tamsamani.Hom (ordinary (tupleSets.{0} 4)) Z),
      Localizes i ∧ Localizes j ∧ Localizes k ∧
      Nonempty (LiftPair forward backward i j) ∧
      Nonempty (LiftPair (tuples forward) (sectionOf backward) i k) := by
  obtain ⟨A,i,u⟩ := existence source
  obtain ⟨B,j,v⟩ := existence (spaces 4)
  obtain ⟨Z,k,w⟩ := existence (tupleSets 4)
  obtain ⟨p,q,⟨r,_⟩,_⟩ := corollary_15_2 original u v w
  exact ⟨A,B,Z,i,j,k,u,v,w,⟨p⟩,⟨r⟩⟩

end
end WeakUnits.Theta.Direct.Tested
