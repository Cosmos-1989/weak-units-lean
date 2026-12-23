module
public import WeakUnits.FoldedProducts
public import WeakUnits.OccupiedSummands

@[expose] public section

/-! # Closure of complete rectangular diagrams under retracts -/

namespace WeakUnits.Theta
open Site
open Pasting (Arrow Simp Map simplex KanObject HEquiv SimpIso)
variable {C : Cat} {X Y Z : Pre C} {n m k : Nat}
namespace Positive
open Strings Collapse.Wreath

namespace Rect
noncomputable section
namespace Multi
open Prolong (lattice rowAt rowMap Segal row_injective)
open Prolong.Full (rows Layer Regular AxisComplete sample sampleModel recover)
open Prolong.Full.InnerIndex (descend rise lane laneMap)
open Row (fibrantModel replace replace_equiv replace_fibrant replace_iff fibrantMap)
open Outer (CompleteSegal)
variable {U V W : Pre (product n)} {R S T : Pre (product (n+1))}

open Pasting (Homotopic identity)

theorem retract_equiv {A B D E : Simp} {a : Map A B} {b : Map D E}
    (i : Map A D) (j : Map B E) (r : Map D A) (s : Map E B)
    (l : i.thenMap r = identity A) (m : j.thenMap s = identity B)
    (u : i.thenMap b = a.thenMap j) (v : r.thenMap a = b.thenMap s)
    (w : HEquiv b) : HEquiv a := by
  obtain ⟨g,h,k⟩ := w
  refine ⟨(j.thenMap g).thenMap r,?_,?_⟩
  · change Homotopic (((a.thenMap j).thenMap g).thenMap r) _
    rw [← u]
    exact ((h.pre i).post r).trans (.of_eq l)
  · change Homotopic ((j.thenMap g).thenMap (r.thenMap a)) _
    rw [v]
    exact ((k.pre j).post s).trans (.of_eq m)

theorem injective_retract (i : Transform X Y) (r : Transform Y X)
    (s : i.thenMap r = Transform.id X) (h : InjectiveFibrant Y) : InjectiveFibrant X := by
  intro A B f u v p
  obtain ⟨g,w⟩ := h f u v (p.thenMap i)
  exact ⟨g.thenMap r,(congrArg (fun j => j.thenMap r) w).trans
    (congrArg (fun j => p.thenMap j) s)⟩

theorem Fold.retract (i : Transform U V) (r : Transform V U)
    (s : i.thenMap r = Transform.id U) (h : Fold n V) : Fold n U := by
  have a : (fromAxis i).thenMap (fromAxis r) = Transform.id _ := by
    rw [← fromAxis_comp,s,fromAxis_id]
  have b : CompleteSegal (extension U) :=
    Assembly.Sums.retract (fromAxis i) (fromAxis r)
      (fun _ _ z => SmallObject.apply_eq a z) h.extend
  apply forward b (injective_retract i r s h.injective) (evaluation U)
  intro t
  exact retract_equiv (a := (evaluation U).val t)
    (((fromAxis i).pull (rho n).toFun).val t) (i.val t)
    (((fromAxis r).pull (rho n).toFun).val t) (r.val t)
    (congrArg (fun z => ((Transform.pull z (rho n).toFun).val t)) a)
    (congrArg (fun z => Transform.val z t) s)
    (congrArg (fun z => Transform.val z t) ((rho n).eval_natural i))
    (congrArg (fun z => Transform.val z t) ((rho n).eval_natural r))
    (h.counit t)

end Multi
end
end Rect
end Positive
end WeakUnits.Theta
