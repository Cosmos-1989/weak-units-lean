module
public import WeakUnits.ProjectedDecompositions

@[expose] public section

/-! # Raising and recovering both equations of a factorization morphism -/
namespace WeakUnits.Theta
open Site Collapse
noncomputable section
namespace Dimension

namespace Decomposition
variable {n : Nat} {X : SetPre (theta n)} {x} {a : X.obj x}

def Triangle (p q : Decomposition X a) (f : (theta n).hom p.shape q.shape) :=
  (theta n).mul p.map f = q.map ∧ X.res f q.label = p.label
theorem reduced {p q : Decomposition X a} {f : (theta n).hom p.shape q.shape}
    (h : p.Triangle q f) : OnGenerators (yo q.shape) f :=
  (Effective.check (representable _) _).mpr (factor_nd p.nd h.2)

theorem unique {p q : Decomposition X a} {f g : (theta n).hom p.shape q.shape}
    (k : Split p.map) (u : p.Triangle q f) (v : p.Triangle q g) : f = g := by
  obtain ⟨s,h⟩ := k
  have e := congrArg ((theta n).mul s) (u.1.trans v.1.symm)
  rwa [← (theta n).assoc,← (theta n).assoc,h,(theta n).left,(theta n).left] at e

end Decomposition

namespace Projected
variable {n : Nat} {X : SetPre (theta n)} {x : (theta (n+1)).Obj}
  {a : X.obj ((Reduction.top n).r.obj x)} {p q : lower X x a}
local notation "R" => Reduction.top n
local notation "J" => Reduction.inclusion n

theorem triangle (f : (theta n).hom p.shape q.shape) :
    (lift p).Triangle (lift q) ((R).i.map f) ↔ p.Triangle q f := by
  let e := Reduction.restricted J X
  have h : (theta (n+1)).mul ((R).toHigher (x := x) p.map) ((R).i.map f) =
      (R).toHigher (x := x) q.map ↔ (theta n).mul p.map f = q.map := by
    rw [post]
    exact ⟨fun w => ((R).lower _).symm.trans
      ((congrArg (R).toLower w).trans ((R).lower _)),congrArg (R).toHigher⟩
  exact and_congr h (Fibre.commutes e f p.label q.label)

theorem recover (g : (theta (n+1)).hom (lift p).shape (lift q).shape)
    (u : (lift p).Triangle (lift q) g) :
    ∃ f : (theta n).hom p.shape q.shape, p.Triangle q f ∧ (R).i.map f = g ∧
      ∀ t : (theta n).hom p.shape q.shape, (R).i.map t = g → t = f := by
  obtain ⟨f,rfl⟩ := (J).full (x := p.shape) (y := q.shape) g
  exact ⟨f,(triangle f).mp u,rfl,fun _ h => (J).faithful h⟩

end Projected
end Dimension
end
end WeakUnits.Theta
