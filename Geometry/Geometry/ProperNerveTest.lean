module
public import Geometry.ThinCategories
public import WeakUnits.SubdivisionTest

@[expose] public section

/-! # Proposition 4.3 for the punctured category of a free nerve on Θ₄ -/

namespace WeakUnits.Theta.GlobularTest.ProperNerve
open Site
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj} {v y u : D.Obj}

/-- All presentations over one principal arrow, with refinement by actual
active maps. Removing the sole globe gives the proper subdivisions. -/
def SubdivisionsAt (G : Collapse.TopGlobe S) (N : SetPre C)
    (z : N.obj G.obj) (basic : Prop) : Prop :=
  ∃ (B : CutMaps.Thin) (Y : B.Obj → C.Obj) (a : ∀ i, N.obj (Y i)),
    Join.FiniteOrder B ∧
    (∀ i, KeepsGenerators S N (a i) ∧ N.res (G.arrow _) (a i) = z) ∧
    (∀ {q} (b : N.obj q), KeepsGenerators S N b → N.res (G.arrow _) b = z →
      ∃ i, Y i = q ∧ HEq (a i) b) ∧
    (∀ i j, Y i = Y j → HEq (a i) (a j) → i = j) ∧
    (∀ i j, B.le i j ↔ ∃ f : C.hom (Y i) (Y j), S.active f ∧ N.res f (a j) = a i) ∧
    (∀ i j (f g : C.hom (Y i) (Y j)), S.active f → S.active g →
      N.res f (a j) = a i → N.res g (a j) = a i → f = g) ∧
    (∃ i, (∀ j, S.globe (Y j) ↔ j = i) ∧ ∀ j, B.le i j) ∧
    let P := Join.sub B (fun i => ¬ S.globe (Y i))
    (Nonempty P.Obj ↔ ¬ basic) ∧
    (¬ basic → ContractibleSpace (SSet.toTop.obj (CategoryTheory.nerve (Geometry.Subdivision.Obj P))))

/-- The proper subdivision test for every cell of an admissible computad, with vertices and generators distinguished. -/ def FreeSubdivisions (G : Collapse.TopGlobe R) (r : ThreeColumns w x)
    (d : GlobeFaces R v y) (f : GlobeFaces R y (w.form (columnRow x 1)))
    (g : GlobeFaces R (w.form (columnRow x 1)) u) :=
  ∀ {O E I J : Type} {a : E → Bool → O}
    {L : SetPre D} {l : NatMap (discrete D O) L} {t : E → L.obj y}, Free d l t a →
    ∀ {b : I → Bool → L.obj y}, Positive d l b →
    ∀ {H : SetPre D} {m : NatMap L H} {s : I → H.obj (w.form (columnRow x 1))},
    Free f m s b → ∀ {c : J → Bool → H.obj (w.form (columnRow x 1))},
    Admissible r f l m c → ∀ {T : SetPre D} {k : NatMap H T} {p : J → T.obj u},
    Free g k p c → ∀ z : T.obj G.obj, SubdivisionsAt G T z
      ((∃ o, k.app (m.app (l.app o)) = z) ∨
       (∃ i, T.res (G.arrow _) (k.app (m.app (t i))) = z) ∨
       (∃ i, T.res (G.arrow _) (k.app (s i)) = z) ∨
       (∃ i, T.res (G.arrow _) (p i) = z))

open Rewriting Collapse Geometry Geometry.Subdivision

/-- Use the actual fibre of shape–label pairs for the order. Its proper
part is definitionally the restriction deleting the unique globe. -/
theorem punctured (X : FreeTower) (z : X.Top) :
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
  intro h
  exact (homeomorphism (Fibre.proper X.T z)).contractibleSpace_iff.mp
    (realized_contractible (X.proposition_4_3 z h))

open Rewriting.Computad

/-- Proposition 4.3 for all free models on the same site as Theorem 1.3.
The ordinary nerve of the proper subdivisions of each composite has contractible realization. -/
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
  exact punctured X z

end WeakUnits.Theta.GlobularTest.ProperNerve
