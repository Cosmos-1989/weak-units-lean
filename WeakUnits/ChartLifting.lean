module
public import WeakUnits.RelativeSieve

@[expose] public section

/-! # Lifting a family of compatible columns with a single fixed outer boundary -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap Sub KanFibration)
variable {Z : Simp} {U V₁ : Sub K} {i : Pasting.Below U V₁}

variable {X : Pre (wreath C)} {A : Boundary (restrict W.step X) Z} {S : Support C}
    {R : Shape C} {J : Columns R}

theorem supported_columns (S : Support C) (J : Columns R)
    (h : ∀ j, S.Supported (J j)) : S.wreathSystem.Supported (Strings.cover J) := by
  let D := S.wreathSystem
  have sub {Y Z : Shape C} (g : Hom Y Z) (i : Hom Z R) (k : D.inert i)
      (u : (Strings.cover J).has i) : (Strings.cover J).has (D.embed (mul g i)) := by
    obtain ⟨_,_,_,e,_⟩ := D.least (D.spec (mul g i)).1 (D.spec (mul g i)).2.1 k
      (D.spec (mul g i)).2.2
    exact e ▸ (Strings.cover J).stable _ u
  rintro Y _ (⟨i,hi,rfl⟩|⟨j,x,g,k,a,rfl⟩)
  · exact sub _ _ (vertex_inert S _ _) (contains_vertex _ _)
  have e : mul a (edge (X := R) j g) =
      mul (mul a (up (S.principal g))) (edge j (S.embed g)) := by
    erw [assoc,up_edge,(S.spec g).2.2]
  erw [e]
  exact sub _ _ (edge_inert (S.spec g).2.1) (contains_edge _ _ (h j _ k))

theorem core_columns (S : Support C) (J : Columns R)
    (h : ∀ j, Below (S.core (R.slot j)) (J j)) :
    Below (S.wreathSystem.core R) (Strings.cover J) := by
  rw [← cover_core]
  rintro _ _ (k|⟨j,x,g,e,u⟩)
  · exact .inl k
  exact .inr ⟨j,x,g,h j g e,u⟩

theorem Tests.project {c : Prop} (g : Tests A S.wreathSystem c) {Y : Shape C}
    (f : Hom Y R) (a : (power X V₁).obj R) :
    ((power X V₁).res f a).post (A.proj Y) = a.post (A.proj R) :=
  PartialMap.ext fun _ _ => g.allMaps f _

theorem Tests.over_chart {c : Prop} (g : Tests A S.wreathSystem c) (p : Chart (power X V₁) J)
    (b : PartialMap V₁ Z) (v : ∀ i hi, (p.obj i hi).post (A.proj (pt C)) = b)
    {Y : Shape C} (f : Hom Y R) (k : (Strings.cover J).has f) :
    (p.label.val f k).post (A.proj Y) = b := by
  obtain ⟨t,h⟩ := p.covered f k
  rw [p.values h k]
  cases h with
  | node i hi => exact (g.project _ _).trans (v i hi)
  | slot j e w a =>
    exact (g.project a _).trans ((g.project (Strings.source _) _).symm.trans
      ((congrArg (fun u => PartialMap.post u (A.proj (pt C))) (p.left j e w)).trans (v _ _)))

end
end Boundary
end Positive
end WeakUnits.Theta
