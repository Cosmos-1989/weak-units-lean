module
public import WeakUnits.TruncatedEquivalence

@[expose] public section

/-! # A map of zero-types is detected by its action on discrete representatives -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

theorem discrete_inj {I : Type} {x y : (discrete I).obj 0}
    (h : (discrete I).cls x = (discrete I).cls y) : x = y :=
  (identity (discrete I)).connected (Quotient.exact h)

theorem discrete_iff {I J : Type} (g : I → J) :
    HEquiv (onDiscrete g) ↔ Function.Injective g ∧ Function.Surjective g := by
  constructor
  · intro e
    refine ⟨fun x y h => discrete_inj (e.one (congrArg (discrete J).cls h)),?_⟩
    intro y
    obtain ⟨x,v⟩ := e.onto y
    exact ⟨x,discrete_inj v⟩
  exact fun h => HEquiv.of_trivial (TrivialFibration.of_bijective (p := onDiscrete g) (fun _ => h.1) (fun _ => h.2))

theorem test_discrete {I J : Type} (f : Map X Y) (g : I → J)
    {p : Map (discrete I) X} {q : Map (discrete J) Y} (k : KanObject Y)
    (u : HEquiv p) (v : HEquiv q)
    (e : ∀ i, Y.cls (f.app (p.app i)) = Y.cls (q.app (g i))) :
    HEquiv f ↔ Function.Injective g ∧ Function.Surjective g := by
  have t := Truncated.iff_of_equiv (discrete_kan _) k v
  have l : HEquiv Y.quotient := .of_trivial (t.mp (discrete_truncated _))
  have d : p.thenMap (f.thenMap Y.quotient) = (onDiscrete g).thenMap (q.thenMap Y.quotient) := by
    apply Map.ext
    intro m i
    refine ((p.thenMap (f.thenMap Y.quotient)).natural (Arrow.drop m) i).trans ?_
    exact ((Y.quotient_zero _).trans ((e i).trans (Y.quotient_zero _).symm)).trans
      ((q.thenMap Y.quotient).natural (Arrow.drop m) (g i)).symm
  rw [← discrete_iff]
  exact ⟨fun w => HEquiv.cancel_right (v.comp l) (d ▸ u.comp (w.comp l)),
    fun w => HEquiv.cancel_right l (HEquiv.cancel_left u (d.symm ▸ w.comp (v.comp l)))⟩
end WeakUnits.Pasting
