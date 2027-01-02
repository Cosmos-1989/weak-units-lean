module
public import Geometry.ObstructionSpaceTest
@[expose] public section
namespace WeakUnits.Geometry.PrincipalTest
open Theta Theta.Site Theta.Attachment
open Pasting (Simp Arrow Map functions)
open Pasting.Arc (atEnd border across)
noncomputable section
variable {C : Cat} {P : SetPre C} {B : Part P} {T : Pre C} {x : C.Obj}

/-- A substitution acts by restriction on the local paths of each proper piece.
No extension at the new principal cell is required. -/
theorem substitution_space (R : Support C) (S : Stage B) (k : InjectiveFibrant T)
    (segal : ∀ z (A : Part (yo (C := C) z)),
      (∀ {x} (f : C.hom x z), A.has f ↔
        ∃ (y : C.Obj) (a : C.hom x y) (b : C.hom y z),
          R.globe y ∧ R.inert b ∧ C.mul a b = f) →
      Pasting.TrivialFibration (restrictMap T (top A)))
    (proper : ∀ i : S.punctured.Obj, ¬ R.globe i.src ∧
      ∀ {x} (f : C.hom x i.src), B.has (P.res f i.label) ↔ ¬ R.active f)
    (e : Fin 2 → (Site.space (full P) T).obj 0) (g : (Site.space B T).obj 1)
    (h : ∀ j, (select T (top B)).app (e j) = atEnd g j)
    {Q : SetPre C} {B' : Part Q} (H : Stage B')
    (u : Fin 2 → (Site.space (full Q) T).obj 0) (w : (Site.space B' T).obj 1)
    (F : Ordinary.Fun S.punctured H.punctured)
    (r : ∀ i : S.punctured.Obj, Map (localPaths u w (F.obj i).label) (localPaths e g i.label))
    (d : Map (localPaths u w H.globe.label) (localPaths e g S.globe.label))
    (faces : ∀ {n} {i j : S.punctured.Obj} (a : S.punctured.Hom i j)
      (b : (localPaths u w (F.obj i).label).obj n) (c : (localPaths u w (F.obj j).label).obj n),
      b.val = c.val.thenMap (T.act (F.map a).val) →
      ((r i).app b).val = ((r j).app c).val.thenMap (T.act a.val))
    (legs : ∀ {n} (i : S.punctured.Obj) (b : (localPaths u w H.globe.label).obj n)
      (c : (localPaths u w (F.obj i).label).obj n), b.val = c.val.thenMap (T.act (H.leg (F.obj i))) →
      (d.app b).val = ((r i).app c).val.thenMap (T.act (S.leg i)))
    (m : Map (Bar.nerve H.punctured) (localPaths u w H.globe.label)) (a : coherent H u w m) :
    let v := Bar.induced F
    let l := v.thenMap (m.thenMap d)
    let ext := ∃ t : (Site.space (full P) T).obj 1, (∀ j, atEnd t j = e j) ∧
      (select T (top B)).app t = g
    coherent S e g l ∧ (∀ z, coherent S e g z → ContinuousMap.Homotopic (realize z).hom (realize l).hom) ∧
    ∀ j : S.punctured.Obj, Obstruction.Connected S.punctured.Hom j →
      Bar.Diagram.Base.OneType (localPaths e g S.globe.label) →
      (ext ↔ ∀ x : space (Bar.nerve S.punctured), ∀ t : FundamentalGroup _ x,
        FundamentalGroup.map (realize l).hom x t = 1) ∧
      ((∀ x : space (Bar.nerve S.punctured), ∀ t : FundamentalGroup _ x,
        FundamentalGroup.map (realize v).hom x t = 1) →
        ext ∧ ContractibleSpace (space (Indexed.Extensions (select T (top B)) e g))) := by
  intro v l ext
  have pull : coherent S e g l := by
    obtain ⟨c,n,b⟩ := a
    refine ⟨fun p => (r p.first).app (c (p.post F)),?_,?_⟩
    · intro k n' z p
      refine (congrArg Subtype.val ((r p.first).natural z (c (p.post F)))).symm.trans ?_
      exact faces (p.front z) _ (c ((p.post F).res z)) (n z (p.post F))
    · intro n' p
      exact legs p.first _ _ (b (p.post F))
  obtain ⟨m₀,_,un,_,_,_,_,_,_⟩ := obstruction_space R S k segal proper e g h
  refine ⟨pull,fun z t => realize_homotopic ((un z t).symm.trans (un l pull)),?_⟩
  intro j conn one
  have k' : SegalFibrant R T := ⟨k,fun z => segal z _ (fun f => R.core_iff f)⟩
  have prop : S.Proper R := ⟨fun i => (proper i).1,fun i =>
    Site.Part.ext fun f => ((proper i).2 f).trans (R.proper_iff f).symm⟩
  let pr := Interval.problem e g h
  obtain ⟨c,n,b⟩ := pull
  let t : (S.family pr).limit.obj 0 :=
    ⟨fun p _ => c p,fun u p _ => Subtype.ext (n u p)⟩
  have ht : S.obstruction pr t = l := Pasting.Map.ext fun p => Subtype.ext (b p).symm
  have ok := (Interval.edge_iff e g h).trans (Stage.obstruction_iff prop k' t)
  rw [ht] at ok
  have det := Holonomy.detect (f := l) (S.target_kan pr k) one (Bar.String.const j 0)
    (Bar.Diagram.Base.nerve_connected conn _)
  have crit : ext ↔ ∀ x : space (Bar.nerve S.punctured), ∀ t : FundamentalGroup _ x,
      FundamentalGroup.map (realize l).hom x t = 1 :=
    ⟨fun y _ z => Loops.null (Holonomy.realize_null (ok.mp y)) z,
      fun y => ok.mpr (det.mpr (y _))⟩
  refine ⟨crit,fun z => ?_⟩
  have y : ext := crit.mpr (by
    intro x t
    dsimp only [l]
    rw [realize_comp]
    exact (Loops.comp (realize v).hom (realize (m.thenMap d)).hom t).trans (by rw [z x t,map_one]))
  exact ⟨y,acyclic_space (Stage.one_type (d := pr) prop k' conn one ((Interval.edge_iff e g h).mp y))⟩

end
end WeakUnits.Geometry.PrincipalTest
