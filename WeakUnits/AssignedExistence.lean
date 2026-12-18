module
public import WeakUnits.AssignedValues

@[expose] public section

/-! # Every section receives a value by induction on the weight of its attaching shape -/
namespace WeakUnits.Theta
open Site
namespace Cellular
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {A : Part K}

variable {I : Type} {T V : SetPre C}

variable {P : Shapes C I} {R : Layers A P} {U : Fillers P T} {a : Label A T}


namespace Layers
variable (R U a)
include R U a

theorem placed (i : I) (p : NatMap (P.obj i) K) (h : R.has i p)
    {x} (s : (P.obj i).obj x) : ∃ b, Assigned R U a (p.app s) b := by
  induction i using (InvImage.wf P.rank Expansion.weight_wf).induction generalizing x with
  | h i ih =>
    have bd {y} (t : (P.obj i).obj y) (k : (P.rim i).has t) :
        ∃ b, Assigned R U a (p.app t) b := by
      by_cases w : A.has (p.app t)
      · exact ⟨_,.old _ w⟩
      obtain ⟨j,q,m,v,u,e⟩ := R.cover _ w
      rw [← e]
      exact ih j (R.lower h m _ _ k u e.symm) q m v
    let b : Label (P.rim i) T :=
      { val := fun t k => (bd t k).choose
        natural := by
          intro x y f t k
          have w := (bd t k).choose_spec.restrict f
          rw [← p.natural] at w
          exact (bd _ ((P.rim i).stable f k)).choose_spec.unique w }
    exact ⟨_,Assigned.apply_cell h b (fun t k => (bd t k).choose_spec) _⟩

theorem total (s : K.obj x) : ∃ b, Assigned R U a s b := by
  by_cases w : A.has s
  · exact ⟨_,.old _ w⟩
  obtain ⟨i,p,h,t,_,rfl⟩ := R.cover _ w
  exact R.placed U a _ p h t

noncomputable def extend : NatMap K T where
  app s := (R.total U a s).choose
  natural f s := (R.total U a _).choose_spec.unique ((R.total U a s).choose_spec.restrict f)

theorem specified (s : K.obj x) : Assigned R U a s ((R.extend U a).app s) :=
  (R.total U a s).choose_spec

theorem boundary (s : K.obj x) (h : A.has s) :
    (R.extend U a).app s = a.val s h := (R.specified U a s).old_eq h

end Layers
end Cellular
end WeakUnits.Theta
