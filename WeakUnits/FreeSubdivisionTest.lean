module
public import WeakUnits.SubdivisionTest

@[expose] public section

/-! # Proposition 4.3 for a tower of universal extensions on Θ₄ -/
namespace WeakUnits.Theta.GlobularTest
open Site
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj} {v y u : D.Obj}
open Rewriting Collapse

theorem test_subdivisions (X : FreeTower) (z : X.Top) :
    SubdivisionsAt (topGlobe 4) X.T z (X.basic z) := by
  refine ⟨Fibre.all X.T z,Fibre.shape,Fibre.label,X.all_finite z,?_,?_,?_,?_,?_,?_,
    X.admits_cut z,?_⟩
  · intro i
    change Fibre X.T z at i
    exact ⟨(keeps_iff i.label).mpr ((Dimension.Effective.check X.effective₃_four i.label).mpr i.nd),i.over⟩
  · intro q b h e
    exact ⟨⟨q,b,(Dimension.Effective.check X.effective₃_four _).mp ((keeps_iff _).mp h),e⟩,rfl,HEq.rfl⟩
  · exact fun _ _ e h => Fibre.ext (Sigma.ext e h)
  · exact fun _ _ => Iff.rfl
  · exact X.rigid z
  · exact ⟨Fibre.principalGlobe X.T z,Fibre.globe_unique,Fibre.first_globe X.effective₃_four⟩
  exact fun h => (Pasting.weakMap_iff _).mpr
    ((Pasting.Shape.contractible_iff _).mp (X.proposition_4_3 z h))

open Rewriting.Computad
/-- Proposition 4.3 for all free models on the same site as Theorem 1.3.
The proper nerve of every composite is weakly contractible. -/
theorem proposition_4_3 :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n))
      (w : ∀ n, Coordinates (S n) (S (n+1))),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧ (S 0).globe (C 0).pt ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, (C (n+1)).pt = (w n).form (columnRow (C n).pt 0)) ∧
      let susp := fun (n : Nat) (x : (C n).Obj) => (w n).form (columnRow x 1)
      (∀ n, (S n).size (C n).pt = 0) ∧
      (∀ n x, (S (n+1)).size (susp n x) = (S n).size x + 1) ∧
      let y := susp 3 (C 3).pt
      let x := susp 2 (C 2).pt
      let u := susp 3 (susp 2 (susp 1 (C 1).pt))
      ∃ (d : GlobeFaces (S 4) (C 4).pt y)
        (f : GlobeFaces (S 4) y (susp 3 x)) (g : GlobeFaces (S 4) (susp 3 x) u)
        (r : ThreeColumns (w 3) x), Tower r d f g ∧
        ∃ G : Collapse.TopGlobe (S 4), G.obj = susp 3 (susp 2 (susp 1 (susp 0 (C 0).pt))) ∧
          (∀ y (p : (C 4).hom G.obj y), (S 4).active p → p = G.arrow y) ∧
          FreeSubdivisions G r d f g := by
  refine ⟨theta,Support.thetaSystem,coordinates,fun _ => rfl,trivial,
    fun _ => ⟨trivial,trivial⟩,fun _ => rfl,?_,?_,faces₁,faces₂,faces₃,
    HorizontalScreen.row,Rewriting.IntrinsicTower.tower,topGlobe 4,rfl,?_,?_⟩
  · intro n
    cases n <;> rfl
  · intro n x
    change 1 + (0 + (Support.thetaSystem n).size x) = (Support.thetaSystem n).size x + 1
    omega
  · exact fun y _ a => thetaGlobeActiveEq 4 (topGlobe 4).globe a ((topGlobe 4).active y)
  intro O E I J a L l t v b j H m s g c u T k p h
  let X : Rewriting.FreeTower := ⟨O,E,I,J,a,L,l,t,v,b,j,H,m,s,g,c,u,T,k,p,h⟩
  intro z
  have e : (∀ i, T.res ((topGlobe 4).arrow _) (k.app (m.app (t i))) = X.ambient₁ (t i)) :=
    fun i => X.principal₁ _
  have l : (∀ i, T.res ((topGlobe 4).arrow _) (k.app (s i)) = X.ambient₂ (s i)) :=
    fun i => X.principal₂ _
  simp only [e,l]
  exact test_subdivisions X z

end WeakUnits.Theta.GlobularTest
