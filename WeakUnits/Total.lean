module
public import WeakUnits.Principal
public import WeakUnits.ThetaGenerators
public import WeakUnits.ThetaCollapseCells

@[expose] public section

/-!
# Reading the principal arrow on the top globe

Every shape in Θₙ receives a unique active map from the n-globe.
Its value specifies the principal arrow even when that arrow is
lower dimensional. Equality of these values detects equality of
nondegenerate globe presentations by uniqueness of collapse.
-/
namespace WeakUnits.Theta
open Site Collapse
variable {n : Nat} {X : SetPre (theta n)} {A : Part X}

noncomputable def total {x} (s : X.obj x) := X.res ((topGlobe n).arrow x) s

theorem total_active {x y} {f : (theta n).hom x y} (s : X.obj y) (a : (Support.thetaSystem n).active f) :
    total (X := X) (X.res f s) = total (X := X) s := by
  unfold total
  rw [X.comp,top_comp n a]

theorem total_globe {x y} {s : X.obj x} {t : X.obj y}
    (g : (Support.thetaSystem n).globe x) (h : (Support.thetaSystem n).globe y) (a : Nondegenerate (Support.thetaSystem n) X s) (b : Nondegenerate (Support.thetaSystem n) X t)
    (e : total (X := X) s = total (X := X) t) : x = y ∧ HEq s t := by
  obtain ⟨r,_,v⟩ := (thetaClosed n).unique
    (thetaGlobeSplit n _ g ((topGlobe n).active x))
    (thetaGlobeSplit n _ h ((topGlobe n).active y)) a b e
  exact ⟨r,v⟩

/-- Geometric conditions on the starting part and on weights. -/
structure Weights (A : Part X) where
  detect : ∀ {x} (s : X.obj x), A.has (total (X := X) s) → A.has s
  count : X.obj (topGlobe n).obj → Weight
  decrease : ∀ {x y} (e : (theta n).hom x y) (s : X.obj y),
    ¬ A.has s → Nondegenerate (Support.thetaSystem n) X s → (Support.thetaSystem n).inert e → (Support.thetaSystem n).size x < (Support.thetaSystem n).size y →
    ¬ A.has (X.res e s) →
      (count (total (X := X) (X.res e s))).lt (count (total (X := X) s))

namespace Weights
variable (W : Weights A)

noncomputable def principal : Principal (Support.thetaSystem n) A (X.obj (topGlobe n).obj) where
  arrow := total (X := X)
  wt := W.count
  total f s out a := by
    have e := total_active (X := X) s a
    refine ⟨fun h => out (W.detect s ?_),e⟩
    rw [← e]
    exact A.stable _ h
  proper := W.decrease

/-- The initial globe maps to every proper presentation. Reduce the
restriction of that presentation to the top globe, then use uniqueness. -/
theorem initial {r : X.obj (topGlobe n).obj} {x y}
    (b : X.obj x) (s : X.obj y) (hb : Nondegenerate (Support.thetaSystem n) X b)
    (out : W.principal.over r b) (gl : (Support.thetaSystem n).globe x) (h : W.principal.over r s) :
    ∃ d, X.res d s = b := by
  obtain ⟨z,p,t,hp,ht,e⟩ := decompose (S := (Support.thetaSystem n)) (X := X) (total (X := X) s)
  have g := thetaSplitGlobe n hp (topGlobe n).globe
  have eq : total (X := X) t = total (X := X) b := by
    have u := thetaGlobeActiveEq n (topGlobe n).globe ((topGlobe n).active z)
      (active_of_split (Support.thetaSystem n) hp)
    exact (congrArg (fun f => X.res f t) u).trans (e.trans (h.2.trans out.2.symm))
  obtain ⟨rfl,a⟩ := total_globe g gl ht hb eq
  cases eq_of_heq a
  obtain ⟨q,v⟩ := hp
  refine ⟨(theta n).mul q ((topGlobe n).arrow y),?_⟩
  rw [← X.comp]
  change X.res q (total (X := X) s) = _
  rw [← e,X.comp,v,X.ident]

theorem absent {r : X.obj (topGlobe n).obj} (h : A.has r) :
    W.principal.grading.old r = full _ := by
  apply Part.ext
  intro x s
  refine ⟨fun _ => trivial,fun _ => Classical.byContradiction fun u => ?_⟩
  have o := (W.principal.fresh s).1 u
  have eq : total (X := X) s.val = r := o.2
  exact o.1 (W.detect s.val (eq.symm ▸ h))

end Weights
end WeakUnits.Theta
