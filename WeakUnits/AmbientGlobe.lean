module
public import WeakUnits.TotalDimension
public import WeakUnits.AllFaces

@[expose] public section

/-! # The principal arrow after including a lower shape in the next Θ site -/

namespace WeakUnits.Theta
open Site Collapse CutMaps Dimension
noncomputable section
namespace Ambient
variable {n : Nat} (T : SetPre (theta (n+1)))

abbrev inc (n : Nat) := (Reduction.top n).i
abbrev lower := T.pull (inc n)

theorem reduce_obj (x : (theta n).Obj) : (Reduction.top n).r.obj ((inc n).obj x) = x := by
  let R := Reduction.top n
  have a : Split (R.counit x) :=
    ⟨Reduction.inverse (Reduction.inclusion n) x,Reduction.counit_left _ _⟩
  have b : Split (Reduction.inverse (Reduction.inclusion n) x) :=
    ⟨R.counit x,Reduction.counit_right _ _⟩
  exact ((thetaClosed n).rigid a (Nat.le_antisymm ((thetaClosed n).lower a)
    ((thetaClosed n).lower b))).1

theorem injective (n : Nat) : Function.Injective (inc n).obj :=
  fun {x y} e => (reduce_obj x).symm.trans
    ((congrArg (Reduction.top n).r.obj e).trans (reduce_obj y))

def raise (r : (lower T).obj (topGlobe n).obj) : T.obj (topGlobe (n+1)).obj :=
  total (X := T) (x := (inc n).obj (topGlobe n).obj) r

theorem split (x : (theta n).Obj) (h : (Support.thetaSystem n).globe x) :
    Split ((topGlobe (n+1)).arrow ((inc n).obj x)) :=
  thetaGlobeSplit _ _ ((Reduction.included_globe n x).mpr h) ((topGlobe _).active _)

theorem raise_injective : Function.Injective (raise T) := by
  intro a b k
  obtain ⟨q,e⟩ := split _ (topGlobe n).globe
  have v := congrArg (T.res q) k
  unfold raise total at v
  erw [T.comp,T.comp,e,T.ident,T.ident] at v
  exact v

theorem degenerate (r : (lower T).obj (topGlobe n).obj) :
    ¬ Nondegenerate (Support.thetaSystem (n+1)) T (raise T r) := by
  intro h
  have u := split _ (topGlobe n).globe
  obtain ⟨e,_⟩ := (thetaClosed _).rigid u
    (Nat.le_antisymm ((thetaClosed _).lower u) (h _ u r rfl))
  exact (tall_iff _ _).mp (top_tall _) ((Reduction.low_iff _ _).mpr ⟨_,e.symm⟩)

theorem total_raise {x} (a : (lower T).obj x) :
    total (X := T) (x := (inc n).obj x) a = raise T (total (X := lower T) a) := by
  have u := (GlobeFaces.include_active n _).mpr ((topGlobe n).active x)
  exact ((T.comp _ _ a).trans (congrArg (fun f => T.res f a) (top_comp _ u))).symm

end Ambient
end
end WeakUnits.Theta
