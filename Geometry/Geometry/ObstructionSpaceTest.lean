module
public import Geometry.ExtensionSpaces
public import WeakUnits.PrincipalHomotopyFibre
public import WeakUnits.StagePaths
public import WeakUnits.HomotopyFibreOfConstants

@[expose] public section

/-! # The strict relative path space as a homotopy fibre of constants -/

namespace WeakUnits.Geometry.PrincipalTest
open Theta Theta.Site Theta.Attachment
open Pasting (Simp Arrow Map functions)
open Pasting.Arc (atEnd border across)
noncomputable section
variable {C : Cat} {P : SetPre C} {B : Part P} {T : Pre C} {x : C.Obj}

/-- Restriction of a simplex at a shape to the specified part of its representable. -/
def boundary (T : Pre C) (A : Part (yo x)) : Map (T.obj x) (Site.space A T) :=
  ⟨fun t => ⟨fun f _ => (T.act f).app t,fun f g _ => (T.comp f g t).symm⟩,
    fun u t => Label.ext fun f _ => (T.act f).natural u t⟩

/-- Keep the two specified endpoint labels and the old path on every old face. -/
def localPaths (e : Fin 2 → (Site.space (full P) T).obj 0) (g : (Site.space B T).obj 1)
    (s : P.obj x) : Simp :=
  Pasting.Fillers.space (boundary T (cut B s))
    (U := Pasting.Track.ends)
    ⟨fun t h => ((border e).val t h).val s trivial,fun u t h =>
      Label.at_eq ((border e).natural u t h) s trivial⟩
    (across (Interval.edge g s))

/-- The point of the function space representing the map. -/
def name {D K : Simp} (m : Map D K) : (functions D K).obj 0 :=
  ⟨fun w => m.app w.1,fun v w => m.natural v w.1⟩

/-- The map taking a simplex to the corresponding constant family. -/
def constants (D K : Simp) : Map K (functions D K) :=
  ⟨fun t => ⟨fun w => K.act w.2 t,fun v w => (K.comp v w.2 t).symm⟩,
    fun u t => Pasting.Map.ext fun w => K.comp w.2 u t⟩

/-- Pull back the endpoint map of paths starting at m along the constant families. -/
abbrev relativeFibre {D K : Simp} (q : (functions D K).obj 0) :=
  Pasting.Fork.obj (Pasting.Fillers.finish q) (constants D K)

/-- A lift of the boundary edge ending at the final cell transports it back
to the fibre F at time zero. K is a path space with both endpoints in F. -/
def transport {X Y : Simp} (p : Map X Y) (e : Fin 2 → X.obj 0) (w : Y.obj 1) (K : Simp) : Prop :=
  let F := (Pasting.Arc.fibre p (atEnd w 0)).toSimp
  (∃ r : (Pasting.PathObject.path X).obj 0,
    (∀ {n} (u : Arrow n 1) (v : Arrow n 0), p.app (r.app (u,v)) = Y.act u w) ∧
    (Pasting.PathObject.ev X 1).app r = e 1 ∧
    ∃ a b : F.obj 0, a.val = (Pasting.PathObject.ev X 0).app r ∧ b.val = e 0 ∧
      Nonempty (ContinuousMap.HomotopyEquiv (space K) (space (Pasting.Fillers.between a b)))) ∧
  (Bar.Diagram.Base.OneType F → Pasting.Truncated K) ∧
  ((∀ a b : F.obj 0, Bar.Diagram.Base.OneType (Pasting.Fillers.between a b)) →
    Bar.Diagram.Base.OneType K)

/-- The comparison with the pullback preserves the principal value simplex by simplex. -/
def equivalentOver (S : Stage B) (e : Fin 2 → (Site.space (full P) T).obj 0)
    (g : (Site.space B T).obj 1)
    (q : (functions (Bar.nerve S.punctured) (localPaths e g S.globe.label)).obj 0) : Prop :=
  let U := Indexed.Extensions (select T (top B)) e g
  ∃ i : Map U (relativeFibre q),
    (∃ a : ContinuousMap.HomotopyEquiv (space U) (space (relativeFibre q)),
      a.toFun = (realize i).hom) ∧
    ∀ {n k} (t : U.obj n) (u : Arrow k 1) (v : Arrow k n),
      (i.app t).snd.val.app (u,v) = (t.val.app (u,v)).val S.globe.label trivial

/-- Every simplex of the obstruction is the restriction of a local solution to
the principal section. For every ordinal operator the initial segment of the
string transports the reindexed local solution back to the first object. -/
def coherent (S : Stage B) (e : Fin 2 → (Site.space (full P) T).obj 0)
    (g : (Site.space B T).obj 1)
    (m : Map (Bar.nerve S.punctured) (localPaths e g S.globe.label)) : Prop :=
  ∃ c : ∀ {n} (p : Bar.String S.punctured n), (localPaths e g p.first.label).obj n,
    (∀ {k n} (v : Arrow k n) (p : Bar.String S.punctured n),
      ((localPaths e g p.first.label).act v (c p)).val =
        (c (p.res v)).val.thenMap (T.act (p.front v).val)) ∧
    (∀ {n} (p : Bar.String S.punctured n),
      (m.app p).val = (c p).val.thenMap (T.act (S.leg p.first)))

private theorem transportModel {X Y : Simp} (p : Map X Y) (e : Fin 2 → X.obj 0)
    (w : Y.obj 1) (h : ∀ j, p.app (e j) = atEnd w j) (k : Pasting.KanFibration p) :
    transport p e w (Indexed.Extensions p e w) := by
  open Pasting.Fillers Pasting.Fillers.Moving in
    obtain ⟨s⟩ := Acyclic.point (fixed_acyclic p w (mark p w e h 1) k)
    obtain ⟨f,a⟩ := transported p w e h k s
    refine ⟨⟨s.val.val,?_,?_,(start p w (mark p w e h 1)).app s,mark p w e h 0,
      rfl,rfl,⟨equivalence (Pasting.KanTest.of_equiv a)⟩⟩,
      zero p w e h k,one p w e h k⟩
    · intro n u v
      exact congrArg (fun q : (Pasting.PathObject.path Y).obj 0 => q.app (u,v)) s.val.property
    exact congrArg Subtype.val (s.property.trans ((Pasting.Fillers.Moving.side p w 1).constant_zero _))

/-- The Segal test concerns only inert globes. No local solution, acyclicity,
coherent cone or comparison equivalence is part of the input. -/
theorem obstruction_space (R : Support C) (S : Stage B) (k : InjectiveFibrant T)
    (segal : ∀ z (A : Part (yo (C := C) z)),
      (∀ {x} (f : C.hom x z), A.has f ↔
        ∃ (y : C.Obj) (a : C.hom x y) (b : C.hom y z),
          R.globe y ∧ R.inert b ∧ C.mul a b = f) →
      Pasting.TrivialFibration (restrictMap T (top A)))
    (proper : ∀ i : S.punctured.Obj, ¬ R.globe i.src ∧
      ∀ {x} (f : C.hom x i.src), B.has (P.res f i.label) ↔ ¬ R.active f)
    (e : Fin 2 → (Site.space (full P) T).obj 0) (g : (Site.space B T).obj 1)
    (h : ∀ j, (select T (top B)).app (e j) = atEnd g j) :
    let D := Bar.nerve S.punctured
    let U := Indexed.Extensions (select T (top B)) e g
    let K := localPaths e g S.globe.label
    let extendsPath := ∃ t : (Site.space (full P) T).obj 1,
      (∀ j, atEnd t j = e j) ∧ (select T (top B)).app t = g
    ∃ m : Map D K, coherent S e g m ∧
      (∀ m' : Map D K, coherent S e g m' → Pasting.Homotopic m m') ∧
      transport (boundary T (cut B S.globe.label)) (Interval.ends e S.globe.label)
        (Interval.edge g S.globe.label) K ∧
      equivalentOver S e g (name m) ∧
      (extendsPath ↔ ∃ z : K.obj 0, Pasting.Homotopic m
        ((Pasting.Fillers.terminate D).thenMap (Pasting.Fillers.basepoint z))) ∧
      (extendsPath → (realize m).hom.Nullhomotopic) ∧
      (Bar.Contracts S.punctured → extendsPath ∧ ContractibleSpace (space U)) ∧
      (∀ j : S.punctured.Obj, Obstruction.Connected S.punctured.Hom j →
        (Pasting.Truncated K → extendsPath ∧ ContractibleSpace (space U)) ∧
        (Bar.Diagram.Base.OneType K →
          (extendsPath ↔ (realize m).hom.Nullhomotopic) ∧
          (extendsPath ↔ ∀ x : space D, ∀ l : FundamentalGroup (space D) x,
            FundamentalGroup.map (realize m).hom x l = 1) ∧
          (extendsPath → ContractibleSpace (space U)))) := by
  have k' : SegalFibrant R T := ⟨k,fun z => segal z _ (fun f => R.core_iff f)⟩
  have a : S.Proper R := ⟨fun i => (proper i).1,fun i =>
    Site.Part.ext fun f => ((proper i).2 f).trans (R.proper_iff f).symm⟩
  let d := Interval.problem e g h
  obtain ⟨s⟩ := Pasting.Fillers.Acyclic.point (Stage.cone_acyclic a k' d)
  let m := S.obstruction d s
  have l := Interval.edge_iff e g h
  have ok := l.trans (Stage.obstruction_iff a k' s)
  refine ⟨m,?_,?_,?_,?_,ok,fun t => Holonomy.realize_null (ok.mp t),?_,?_⟩
  · refine ⟨fun p => s.val p (Arrow.drop _),?_,fun _ => rfl⟩
    intro r n v p
    exact congrArg Subtype.val (s.natural v p (Arrow.drop _))
  · rintro m' ⟨c,nat,project⟩
    let t : (S.family d).limit.obj 0 :=
      ⟨fun p _ => c p,fun u p _ => Subtype.ext (nat u p)⟩
    have ht : S.obstruction d t = m' :=
      Pasting.Map.ext fun p => Subtype.ext (project p).symm
    have z := congrArg (S.based d).projMap.onLimit.components
      (Bar.Diagram.Base.unique_component (Stage.cone_acyclic a k' d) s t)
    exact (Bar.Diagram.Base.map_path z).trans (.of_eq ht)
  · have z : localPaths e g S.globe.label = Indexed.Extensions
        (boundary T (cut B S.globe.label)) (Interval.ends e S.globe.label)
        (Interval.edge g S.globe.label) := Interval.local_path e g h S.globe.label
    rw [z]
    exact transportModel _ _ _ (Interval.sides e g h S.globe.label) (evaluate_fib k _)
  · obtain ⟨i,hu,w⟩ := S.homotopy_fibre d s a k'
    change equivalentOver S e g (Bar.Diagram.Base.named (S.obstruction d s))
    refine Eq.mpr (congrArg (equivalentOver S e g) (Bar.Diagram.Base.named_readCone (S.based d) s)) ?_
    refine ⟨i,⟨equivalence (Pasting.KanTest.of_equiv hu),rfl⟩,?_⟩
    intro n r t u v
    exact congrArg (fun q : Map d.solutions (S.target d) => (q.app t).val.app (u,v)) w
  · intro b
    have y : Pasting.Fillers.Acyclic d.solutions := Stage.contractible_index a k' d b
    exact ⟨l.mpr (Pasting.Fillers.Acyclic.point y),acyclic_space y⟩
  intro j conn
  constructor
  · intro z
    have y : Pasting.Fillers.Acyclic d.solutions := Stage.zero_type (d := d) a k' conn z
    exact ⟨l.mpr (Pasting.Fillers.Acyclic.point y),acyclic_space y⟩
  intro z
  have det := Holonomy.detect (f := m) (S.target_kan d k) z (Bar.String.const j 0)
    (Bar.Diagram.Base.nerve_connected conn _)
  refine ⟨⟨fun v => Holonomy.realize_null (ok.mp v),fun u =>
    ok.mpr (det.mpr fun w => Loops.null u w)⟩,
    ⟨fun v _ w => Loops.null (Holonomy.realize_null (ok.mp v)) w,
      fun p => ok.mpr (det.mpr (p _))⟩,
    fun v => acyclic_space (Stage.one_type (d := d) a k' conn z (l.mp v))⟩

end
end WeakUnits.Geometry.PrincipalTest
