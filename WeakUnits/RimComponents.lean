module
public import WeakUnits.PathFibre
public import WeakUnits.RimEquivalence

@[expose] public section

/-! # Detecting zero-truncated top fibres on representatives of components -/
namespace WeakUnits.Theta
open Site
open Pasting (Simp Map KanObject KanFibration TrivialFibration Truncated SimpIso HEquiv Homotopic)
variable {C : Cat} {S : Support C} {d : Height S}
    {x y z w : C.Obj} {K L : SetPre C} {X Y : Pre C} {n : Nat}
noncomputable section

theorem truncated_if_inhabited (K : Simp) (h : ∀ _ : K.obj 0, Truncated K) :
    Truncated K := by
  intro X U V
  by_cases e : Nonempty (K.obj 0)
  · exact h (Classical.choice e)
  intro j a b _
  have no {m} (t : X.obj m) (v : V.has t) : False := by
    obtain ⟨x,_⟩ := K.quotient_onto 0 (b.val t v)
    exact e ⟨x⟩
  exact ⟨⟨fun t ht => (no t ht).elim,fun _ t ht => (no t ht).elim⟩,
    Pasting.PartialMap.ext fun t ht => (no t (j t ht)).elim,
    Pasting.PartialMap.ext fun t ht => (no t ht).elim⟩

namespace Rim
variable (r : Rim d z w)

def wallOf (t : (X.obj w).obj 0) : ParallelPair S z (X.level 0) :=
  r.pair (K := X.level 0) (((d.unit X).val w).app t)

theorem side_at (t : (X.obj w).obj 0) (i : Bool) :
    (r.wallOf (X := X) t).side i = (X.act (r.face i)).app t := rfl

theorem check_components (k : InjectiveFibrant X)
    (u : ∀ t : (X.obj w).obj 0, ∃ v : (X.obj w).obj 0,
      (X.obj w).cls v = (X.obj w).cls t ∧ Truncated (r.fibre X (r.wallOf (X := X) v))) :
    r.ZeroFibres X := by
  intro p
  apply (r.iso p).truncated
  apply truncated_if_inhabited
  intro t
  obtain ⟨v,a,l⟩ := u t.val
  have e : ((d.right X).obj w).cls (r.bound (r.wallOf (X := X) v)) =
      ((d.right X).obj w).cls (r.bound p) := by
    refine (congrArg ((d.right X).obj w).cls
      (r.bound_pair (K := X.level 0) (((d.unit X).val w).app v))).trans ?_
    exact (congrArg ((d.unit X).val w).components a).trans
      (congrArg ((d.right X).obj w).cls (t.property.trans (((d.right X).obj w).constant_zero _)))
  apply (Pasting.PathObject.truncated_iff (d.unit_fibration k w) e).mp
  exact (r.iso _).symm.truncated l

end Rim

end
end WeakUnits.Theta
