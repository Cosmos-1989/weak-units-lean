module
public import WeakUnits.WeakArrows

@[expose] public section

/-! # The universal property on all parameterized homotopy classes -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Axis
open CutMaps.Nerve (ordinal)
open Ordinary (Relative RelFun)
variable {C D : Relative.{1,0}} {Z : Space.{1} 1} {K : Space.{1} 0}

theorem extend_marked (h : Ids C) (d : Fibrant Z) (w : Intervals Z)
    (g : Hom (family (ordinary C) K) Z) (e : Inverts g) :
    ∃ a : Hom (family (nerve C) K) Z, Homotopic ((withParam (includeNerve h) K).comp a) g := by
  let c := comparison d w
  obtain ⟨a,t⟩ := c.lift _ (on_diagonal g e)
  refine ⟨a,?_⟩
  erw [← compat h c (K := K) a]
  exact t.pre (withParam (sectionMap h) K)

theorem detect_marked (h : Ids C) (d : Fibrant Z) (w : Intervals Z)
    {a b : Hom (family (nerve C) K) Z}
    (e : Homotopic ((withParam (includeNerve h) K).comp a)
      ((withParam (includeNerve h) K).comp b)) : Homotopic a b := by
  let c := comparison d w
  apply c.reflect (T := parameters C K)
  apply diagonal_injective h w
  rw [compat,compat]
  exact e

end MG

end
end WeakUnits.Rezk.Kan
