module
public import Geometry.ReadHomotopyLifts
public import Geometry.ExtensionSpaces
public import Geometry.PureComparisonInput
public import WeakUnits.FreePresentationData
public import WeakUnits.SubstitutedPaths

@[expose] public section

/-! # Pullback of the relative obstruction along a substitution

The path on the enlarged alphabet is given on the old part only.
Relabelling can identify presentations, but does not change the
lifting problem on the principal globe.
-/
namespace WeakUnits.Geometry.Extension
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Attachment
open Theta.Positive.PureSite.Term
open Theta.Positive.PureSite.Term.Step
open Pasting (Contraction SimpIso HEquiv Homotopic)
open Pasting.Fillers (Acyclic finish)
open Pasting.Arc (atEnd)
open Bar.Diagram.Base (nerve_connected)
noncomputable section
variable {n : ℕ} {P Q : SetPre (siteCat n)} {p : Cell P}
    (f : Site.NatMap P Q) (A : Step p) (H : Step (f.app p))
    (a : ∀ q, A.old q → H.old (f.app q)) {Y : Pre (siteCat n)}

private theorem reflects_old {x : (siteCat n).Obj} (s : A.larger.obj x)
    (b : H.smaller.has ((transfer f A H a).map.app s)) : A.smaller.has s := by
  by_contra h
  have t := Step.high h
  have e : total t (f.app s.val) = f.app p :=
    (natural_total f t s.val).symm.trans (congrArg f.app (Step.new_total h t))
  exact H.fresh ((congrArg H.old e).mp (b.2 t))

/-- Restriction is invertible at the globe even for a non-injective substitution. -/
def globeIso {K : Pasting.Simp} {U : Pasting.Sub K} (d : Problem H.smaller Y U) :
    SimpIso (H.stage.target d) (A.stage.target (problem f A H a d)) where
  «to» := onGlobe f A H a d
  inv :=
    { app := fun w => ⟨w.val,fun t u => ⟨(w.property t u).1,by
        apply Label.ext
        intro y g b
        have e := (transfer f A H a).map.natural g A.topCell
        have r := (congrArg H.smaller.has e).mpr b
        exact (Problem.read_old w t u g (reflects_old f A H a _ r)).trans
          ((d.base.val t trivial).congr r b e)⟩⟩
      natural := fun _ _ => rfl }
  left := fun _ => rfl
  right := fun _ => rfl

variable (e : Fin 2 → (Theta.Site.space (full H.larger) Y).obj 0)
    (g : (Theta.Site.space H.smaller Y).obj 1)
    (h : ∀ j, (select Y (top H.smaller)).app (e j) = atEnd g j)
    {s : (H.transports e g h).obj 0} (c : Contraction (finish s))
    (b : (H.choicesSpace e g h).obj 0)

/-- Compute the obstruction in the transported path space of the substituted
term. No choice of a path over the substituted term is used. -/
theorem substitution_test (k : SegalFibrant (system n) Y) :
    let m := transfer f A H a
    A.CanExtend (m.endpoints e) (m.oldPath g) ↔
      Vanishes ((Bar.induced (change f p)).thenMap (obstructionMap c b)) := by
  let m := transfer f A H a
  let d := Interval.problem e g h
  have t := A.extends_iff (problem f A H a d) k ((onCones f A H a d).app b)
  rw [Step.substitution] at t
  change Nonempty ((m.pull (Interval.problem e g h)).solutions.obj 0) ↔
    Vanishes (((Bar.induced (change f p)).thenMap (H.atNerve d b)).thenMap
      (onGlobe f A H a d)) at t
  rw [PairMap.pull_paths] at t
  let z := (Bar.induced (change f p)).thenMap (H.atNerve d b)
  exact (A.canExtend_iff _ _).trans
    (t.trans ((vanishes_iff z (HEquiv.of_iso (globeIso f A H a d))).trans
      (vanishes_iff z (inFibre_equiv k c)).symm))

/-- The critical dimension. It is the image of the fundamental group under
the composite which matters, even if the obstruction upstairs is nonzero. -/
theorem substitution_loops (k : Target 2 Y) (u : HasRoutes p)
    (v : (Bar.nerve (Term.presentations p)).obj 0) :
    let m := transfer f A H a
    A.CanExtend (m.endpoints e) (m.oldPath g) ↔
      Holonomy.ZeroAt ((Bar.induced (change f p)).thenMap (obstructionMap c b)) v := by
  obtain ⟨i,l⟩ := u
  have w : Bar.Diagram.Base.OneType (pathSpace s) := H.starting_fibre g k _ _
  exact (substitution_test f A H a e g h c b k.fibrant).trans
    (Holonomy.detect (pathSpace_kan k.fibrant s) w v (nerve_connected l v))

/-- If substitution alone kills the fundamental group then *all* compatible
endpoint data and paths on the substituted proper part pull back to
extendible paths, with contractible spaces of strict extensions. -/
theorem kills_loops (k : Target 2 Y) (u : HasRoutes p)
    (v : (Bar.nerve (Term.presentations p)).obj 0)
    (z : Holonomy.ZeroAt (Bar.induced (change f p)) v)
    (h : ∀ j, (select Y (top H.smaller)).app (e j) = atEnd g j) :
    let m := transfer f A H a
    A.CanExtend (m.endpoints e) (m.oldPath g) ∧
      Acyclic (A.paths (m.endpoints e) (m.oldPath g)) ∧
      ContractibleSpace (space (A.paths (m.endpoints e) (m.oldPath g))) := by
  obtain ⟨r,t,d⟩ := H.choices_exist e g h k.fibrant
  obtain ⟨s⟩ := Acyclic.point r
  obtain ⟨b⟩ := Acyclic.point t
  obtain ⟨c⟩ := d s
  have w := (substitution_loops f A H a e g h c b k u v).mpr (by
    intro l
    rw [realize_comp]
    exact (Loops.comp (realize (Bar.induced (change f p))).hom
      (realize (obstructionMap c b)).hom l).trans (by rw [z l,map_one]))
  obtain ⟨i,x⟩ := u
  let m := transfer f A H a
  have r : Acyclic (A.paths (m.endpoints e) (m.oldPath g)) :=
    A.contractible_if_exists _ _ ((transfer f A H a).match_ends e g h) x k
      ((A.canExtend_iff _ _).mp w)
  exact ⟨w,r,acyclic_space r⟩

/-- Transfer on the nose uses the specified endpoints and the specified old path. -/
theorem pull_problem :
    let m := transfer f A H a
    problem f A H a (Interval.problem e g h) =
      Interval.problem (m.endpoints e) (m.oldPath g) (m.match_ends e g h) := by
  unfold problem PairMap.pull Interval.problem
  simp only [Indexed.endpoints,Indexed.image]

/-- Transported obstruction maps commute up to homotopy. The same
equivalence of path spaces works for every pair of cone choices. -/
theorem transported_square (k : SegalFibrant (system n) Y)
    {t : (A.transports ((transfer f A H a).endpoints e)
      ((transfer f A H a).oldPath g) ((transfer f A H a).match_ends e g h)).obj 0}
    (d : Contraction (finish t)) :
    ∃ F : ContinuousMap.HomotopyEquiv (space (pathSpace s)) (space (pathSpace t)),
      ∀ u v, ContinuousMap.Homotopic
        (F.toFun.comp ((realize (obstructionMap c u)).hom.comp
          (realize (Bar.induced (change f p))).hom))
        (realize (obstructionMap d v)).hom := by
  let D := Interval.problem e g h
  have bridge (W : Problem A.smaller Y Pasting.Track.ends)
      (w : problem f A H a D = W) :
      ∃ φ : Pasting.Map (H.stage.target D) (A.stage.target W), HEquiv φ ∧
        ∀ u v, Homotopic (((Bar.induced (change f p)).thenMap
          (H.atNerve D u)).thenMap φ) (A.atNerve W v) := by
    subst W
    refine ⟨(globeIso f A H a D).to,HEquiv.of_iso _,fun u v => ?_⟩
    exact A.independent _ k ((onCones f A H a D).app u) v
  obtain ⟨φ,z,w⟩ := bridge _ (pull_problem f A H a e g h)
  obtain ⟨i,l,r⟩ := inFibre_equiv k c
  have hi : HEquiv i := ⟨inFibre c,r,l⟩
  refine ⟨equivalence (Pasting.KanTest.of_equiv (hi.comp (z.comp (inFibre_equiv k d)))),?_⟩
  intro u v
  let q := (Bar.induced (change f p)).thenMap (H.atNerve D u)
  have y : Homotopic
      (((Bar.induced (change f p)).thenMap (obstructionMap c u)).thenMap
        (i.thenMap (φ.thenMap (inFibre d)))) (obstructionMap d v) :=
    (((l.pre q).post φ).trans (w u v)).post (inFibre d)
  have j := realize_homotopic y
  rw [realize_comp,realize_comp] at j
  exact j

open CategoryTheory
open scoped Simplicial
open Sites Sites.Prescribed
open Sites.Inert (domain)
open Sites.Diagrams.Families (tensorValue tensorMap Fills)

/-- Relabelling of all old sections, including every lower-dimensional one. -/
def oldMap : domain A.smaller ⟶ domain H.smaller :=
  let m := transfer f A H a
  action (X := A.smaller.asPre) (Y := H.smaller.asPre)
    ⟨fun s => ⟨m.map.app s.val,m.carry _ s.property⟩,
      fun i s => Subtype.ext (m.map.natural i s.val)⟩

variable (B : Fin 2 → (nerve H.larger ⟶ target Y))
    (w : tensorValue (domain H.smaller) Δ[1] ⟶ target Y)
    (l : ∀ j, embedding H.smaller ≫ B j = time _ j ≫ w)

def readOld := reading (D := H.smaller) (fun x => x.property.1 rfl) B w l

def readPull : Reading A.smaller (fun j => action (transfer f A H a).map ≫ B j)
    (tensorMap (oldMap f A H a) (𝟙 Δ[1]) ≫ w) := by
  let m := transfer f A H a
  let r := readOld f H B w l
  refine ⟨fun x => x.property.1 rfl,m.endpoints r.ends,m.oldPath r.path,?_,?_,
    m.match_ends r.ends r.path r.agrees⟩
  · intro j
    exact congrArg (fun y => (total A.larger).hom ≫ action m.map ≫
      (total H.larger).inv ≫ y) (r.left j)
  exact congrArg (fun y => tensorMap (oldMap f A H a) (𝟙 Δ[1]) ≫ y) r.right

/-- The actual relative homotopy on the smaller nerve, for an arbitrary
given boundary homotopy on the enlarged alphabet. -/
theorem pull_homotopy (k : Target 2 Y) (u : HasRoutes p)
    (v : (Bar.nerve (Term.presentations p)).obj 0)
    (z : Holonomy.ZeroAt (Bar.induced (change f p)) v)
    (l : ∀ j, embedding H.smaller ≫ B j = time _ j ≫ w) :
    let ends := fun j => action (transfer f A H a).map ≫ B j
    let path := tensorMap (oldMap f A H a) (𝟙 Δ[1]) ≫ w
    let ex := solutions (embedding A.smaller) ends path
    Joins (embedding A.smaller) path (ends 0) (ends 1) ∧
      Fills ex ∧ ContractibleSpace (SSet.toTop.obj ex) := by
  let r := readOld f H B w l
  let t := readPull f A H a B w l
  obtain ⟨j,q,_⟩ := kills_loops f A H a r.ends r.path k u v z r.agrees
  exact ⟨t.lifts.mpr j,t.fills q⟩

section Faces
open Theta.Indexed.Computads Theta.Indexed.CellLevel
open Cells Cells.Native Cells.Native.Levels
open Adjoin

/-- Remark 9.3 on two free towers. The old sections are exactly the lower
skeleton and all iterated proper factors. The map on their nerves is
induced by relabelling, with no assumption of distinct labels. -/
theorem remark_9_3 {O O' : Type} (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
    (E' : Adjoin at₁ (onObjectsOnly O')) (F' : Adjoin at₂ E'.out)
    {X : Full (theta 4)} {Z : Diagrams.Pure}
    (k : Complete X) (t : Truncated X) (r : Replacement X Z)
    (f : Site.NatMap (at₂.hi.nerve F.out) (at₂.hi.nerve F'.out))
    (p : Cell (at₂.hi.nerve F.out)) (u : ¬ F.generator p)
    (v : (Bar.nerve (Term.presentations p)).obj 0)
    (z : Holonomy.ZeroAt (Bar.induced (change f p)) v) :
    let A := (faces_data E F).grade.minimal p
    let H := (faces_data E' F').grade.minimal (f.app p)
    let Y := Presents.lower₂ (Prescribed.extend Z)
    let a : ∀ q, A.old q → H.old (f.app q) := fun _ => factor_image f
    ∀ (B : Fin 2 → (nerve H.larger ⟶ target Y))
      (w : tensorValue (domain H.smaller) Δ[1] ⟶ target Y),
      (∀ j, embedding H.smaller ≫ B j = time _ j ≫ w) →
      let ends := fun j => action (transfer f A H a).map ≫ B j
      let path := tensorMap (oldMap f A H a) (𝟙 Δ[1]) ≫ w
      let ex := solutions (embedding A.smaller) ends path
      Joins (embedding A.smaller) path (ends 0) (ends 1) ∧
        Fills ex ∧ ContractibleSpace (SSet.toTop.obj ex) := by
  intro A H Y a B w l
  have d : Target 2 Y := (r.presents k).degree₂ ((complete_iff _).mp k) ((truncated_iff _).mp t)
  exact pull_homotopy f A H a B w d ((faces_data E F).connected p u) v z l

end Faces

end
end WeakUnits.Geometry.Extension
