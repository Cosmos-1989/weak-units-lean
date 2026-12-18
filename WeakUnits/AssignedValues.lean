module
public import WeakUnits.CellularShapes

@[expose] public section

/-! # Uniqueness and stability of values determined by prescribed extensions -/
namespace WeakUnits.Theta
open Site
namespace Cellular
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {A : Part K}

variable {I : Type} {T V : SetPre C}

variable {P : Shapes C I} {R : Layers A P} {U : Fillers P T} {a : Label A T}


namespace Assigned

theorem old_eq {s : K.obj x} {r : T.obj x} (h : Assigned R U a s r) (k : A.has s) :
    r = a.val s k := by
  cases h with
  | old => rfl
  | place m _ _ t v => exact False.elim (R.disjoint m t v k)

theorem unique {s : K.obj x} {r t : T.obj x} (h : Assigned R U a s r)
    (k : Assigned R U a s t) : r = t := by
  induction h with
  | old _ g => exact (k.old_eq g).symm
  | @place i p e b uses x s v ih =>
    generalize eq : p.app s = u at k
    cases k with
    | old t h => exact False.elim (R.disjoint e s v (eq.symm ▸ h))
    | @place j q l c req _ t w =>
      obtain ⟨rfl,g,f⟩ := R.separate e l s t v w eq
      cases eq_of_heq g
      cases eq_of_heq f
      have y : b = c := Label.ext fun t h => ih t h (req t h)
      rw [y]

theorem apply_cell {i p} (h : R.has i p) (b : Label (P.rim i) T)
    (uses : ∀ {y} (t : (P.obj i).obj y) k, Assigned R U a (p.app t) (b.val t k))
    (s : (P.obj i).obj x) : Assigned R U a (p.app s) ((U.extend i b).app s) := by
  by_cases d : (P.rim i).has s
  · rw [U.agrees i b s d]
    exact uses s d
  exact .place h b uses s d

theorem restrict {s : K.obj y} {r : T.obj y} (h : Assigned R U a s r) (f : C.hom x y) :
    Assigned R U a (K.res f s) (T.res f r) := by
  cases h with
  | old t h =>
    rw [← a.natural]
    exact .old _ _
  | @place i p e b uses _ s _ =>
    rw [← p.natural,← (U.extend i b).natural]
    exact apply_cell e b uses _
end Assigned
end Cellular
end WeakUnits.Theta
