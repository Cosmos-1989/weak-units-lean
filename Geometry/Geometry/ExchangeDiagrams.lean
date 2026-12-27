module
public import Geometry.RestrictionIsofibration

@[expose] public section

/-! # Exchanging a simplicial family of diagrams with its indexing diagram -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related Inverses Categorical Pair diagrams pointIn)
variable {K L X Y Z T : SSet.{u}}

def exchangeDiagrams (f : X ⟶ diagrams Y T) : Y ⟶ diagrams X T :=
  transpose (uncurry f)

theorem exchange_twice (f : X ⟶ diagrams Y T) :
    exchangeDiagrams (exchangeDiagrams f) = f := by
  unfold exchangeDiagrams transpose
  rw [uncurry_curry,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp,curry_uncurry]

theorem exchange_inj {f g : X ⟶ diagrams Y T} (e : exchangeDiagrams f = exchangeDiagrams g) :
    f = g :=
  (exchange_twice f).symm.trans ((congrArg exchangeDiagrams e).trans (exchange_twice g))

theorem exchange_related {f g : X ⟶ diagrams Y T} (h : Related f g) :
    Related (exchangeDiagrams f) (exchangeDiagrams g) := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact ⟨rotate (uncurry t), by rw [rotate_at,exchangeDiagrams,uncurry_natural_left],
    by rw [rotate_at,exchangeDiagrams,uncurry_natural_left]⟩

theorem exchange_pre (f : X ⟶ diagrams Y T) (i : K ⟶ X) :
    exchangeDiagrams (i ≫ f) = exchangeDiagrams f ≫ (pre i).app T := by
  rw [exchangeDiagrams,uncurry_natural_left,transpose_restrict,exchangeDiagrams]

theorem exchange_post (f : X ⟶ diagrams Y T) (i : K ⟶ Y) :
    exchangeDiagrams (f ≫ (pre i).app T) = i ≫ exchangeDiagrams f := by
  apply exchange_inj
  rw [exchange_twice,exchange_pre,exchange_twice]

theorem point_of_vertex (g : X ⟶ Y) (x : X _⦋0⦌) :
    pointIn x ≫ g = pointIn (g.app _ x) := by
  apply (SSet.unitHomEquiv Y).injective
  exact (SimplicialHo.evaluate_point x g).trans ((SSet.unitHomEquiv _).apply_symm_apply _).symm

theorem point_name (f : X ⟶ T) : pointIn (vertices X T f) = curry' f :=
  (SSet.unitHomEquiv _).symm_apply_apply _

theorem exchange_evaluate (f : X ⟶ diagrams Y T) (x : X _⦋0⦌) :
    exchangeDiagrams f ≫ evaluate T x = (vertices Y T).symm (f.app _ x) := by
  let g := (vertices Y T).symm (f.app _ x)
  have e : pointIn x ≫ f = curry' g :=
    (point_of_vertex f x).trans (by
      rw [← point_name,show vertices Y T g = _ from (vertices _ _).apply_symm_apply _])
  have t : Y ◁ pointIn x ≫ uncurry f = (ρ_ Y).hom ≫ g := by
    rw [← uncurry_natural_left,e,curry',uncurry_curry]
  have w : exchangeDiagrams f ≫ evaluate T x =
      (ρ_ Y).inv ≫ Y ◁ pointIn x ≫ uncurry f := by
    rw [evaluate,exchangeDiagrams,transpose]
    rw [← Category.assoc,← Category.assoc]
    have c := uncurry_curry ((β_ X Y).hom ≫ uncurry f)
    rw [uncurry_eq] at c
    refine Eq.trans ?_ (congrArg (fun k => (λ_ Y).inv ≫ pointIn x ▷ Y ≫ k) c)
    rfl
  rw [w,t,Iso.inv_hom_id_assoc]

end
end WeakUnits.Geometry.Joyal
