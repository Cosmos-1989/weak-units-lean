module
public import WeakUnits.VisibleCoherentLabels
public import WeakUnits.PureStrictMapping
@[expose] public section
/-! # Complete marked realization and its equivalence test -/
namespace WeakUnits.Geometry.MarkedSpaceTest
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Cells Cells.Native Cells.Native.Recognition
open Cells.Native.Recognition.Visible (Tests Units rooms Inside relation)
open Pasting (ConnectedBy HEquiv)
noncomputable section
/-- The product of injective simplex categories and its rectangular functor. -/
def axes : (n : Nat) → Wide (Rect.product n) :=
  Nat.rec (motive := fun n => Wide (Rect.product n)) (Wide.all _) (fun _ W => Rect.inj W)
def rho : (n : Nat) → Index (axes n) (site n) :=
  Nat.rec (motive := fun n => Index (axes n) (site n))
    ⟨⟨fun _ => (),fun _ => (),fun _ => rfl,fun _ _ => rfl⟩,fun _ => trivial⟩ (fun _ F => Rect.next F)
variable {n : Nat} {X : Pre (theta n)} {R : Space (axes n)}
abbrev Rows (X : Pre (theta n)) := (restrict (site n) X).pull (rho n)
abbrev Grid (U : Globular n) := (U.nerve .unit).pull (rho n)

/-- The arrows of the replacement are objectwise homotopy equivalences.
The target has the injective lifting property on all rectangular diagrams. -/
def Resolved (e : Mor (Rows X) R) : Prop :=
  (∀ x, HEquiv (e.val x)) ∧
  ∀ {A B : Space (axes n)} (i : Mor A B), (∀ x m, Function.Injective (@(i.val x).app m)) →
    (∀ x, Pasting.WeakMap (i.val x)) → ∀ p : Mor A R, ∃ q : Mor B R, i.seq q = p

/-- Restrict a whole simplicial family to rectangles and apply the replacement. -/
def projection (U : Globular n) (e : Mor (Rows X) R) :
    Pasting.Map ((U.nerve .unit).maps (restrict (site n) X)) ((Grid U).maps R) :=
  ⟨fun f => (f.pull (rho n)).seq e,fun _ _ => rfl⟩


def Comparison {L X Y : Pasting.Simp} (i : Pasting.Map L X) (f : Pasting.Map X Y) :=
  ∃ (K : Pasting.Simp) (j : Pasting.Map K Y) (u : Pasting.Map L K),
    (∀ m, Function.Injective (@j.app m)) ∧ HEquiv u ∧ i.thenMap f = u.thenMap j ∧
    ∀ {m} (r : Y.obj m), (∃ b, j.app b = r) ↔ ∀ a : Fin (m+1), ∃ v : L.obj 0,
      ConnectedBy Y (f.app (i.app v)) (Y.act (Pasting.Arrow.pick a) r)
structure Disks where
  high : ∀ n : Nat, Fin n → (theta n).Obj
  low : ∀ n : Nat, Fin n → (theta n).Obj
  drop : ∀ n : Nat, ∀ i : Fin n, (theta n).hom (high n i) (low n i)
  first : ∀ n, high (n+1) 0 = susp (theta n).pt
  next : ∀ n (i : Fin n), high (n+1) i.succ = susp (high n i)
  base : ∀ n, low (n+1) 0 = (theta (n+1)).pt
  lower : ∀ n (i : Fin n), low (n+1) i.succ = susp (low n i)
  start : ∀ n, HEq (drop (n+1) 0) ((theta (n+1)).last (susp (theta n).pt))
  lift : ∀ n (i : Fin n), HEq (drop (n+1) i.succ) (up (drop n i))
variable {B : Type} {d w : Nat} {S : Signature B d w}
abbrev Marks (D : Disks) (U : Tower w S n) :=
  ∀ a : B, ∀ i : Fin n, (U.system.atShape (D.high n i)).X a → Prop
def changeShape (U : Tower w S n) {x y : (theta n).Obj} {a : B} (e : x = y)
    (v : (U.system.atShape y).X a) : (U.system.atShape x).X a :=
  cast (congrArg (fun t => (U.system.atShape t).X a) e.symm) v

/-- The marked 1-cells are exactly loops acting by identity on both sides.
The successor marks are determined by the same test within each hom. -/
def Records (D : Disks) : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    (U : Tower w S n) → {Y : B → Pre (theta n)} → Family U Y → Marks D U → Prop
  | _,_,_,_,.last _,_,_,_ => True
  | _,d,n+1,_,.step h A V,_,q,M =>
    ∃ r : Family V (rooms q), Inside q r ∧
      (∀ a (t : Cells.Native.String V.system a (susp (theta n).pt)),
       M a 0 (changeShape (.step h A V) (D.first n) t) ↔
       ∃ x : A.X a, ∃ v : Cells.Hom (V.system.atShape (theta n).pt) x x,
         Acts _ ⟨d,h⟩ rfl (relation r) v ∧ Cells.Native.String.bead (N := V.system) v = t) ∧
      Records D V r (fun b i t => M b.wall i.succ (changeShape (.step h A V)
        (D.next n i) (Cells.Native.String.bead (N := V.system) t)))

/-- A source has the recursive coverage tests including the top bijection.
No extension or marked universal property is assumed. -/
abbrev Source (n : Nat) := {U : Globular n // ∃ Y : PUnit → Pre (theta n),
  (∀ a, Theta.Direct.Models (Y a)) ∧ ∃ q : Family U Y, Tests U q}
abbrev N (A : Source n) := A.val.nerve .unit
variable {D : Disks} {A B' C : Source n}
def Keep (M : ∀ U : Source n, Marks D U.val) (f : Mor (N A) (N B')) :=
  ∀ i v, M A .unit i v → M B' .unit i ((f.val _).app (m := 0) v)
def identity (A : Source n) : Mor (N A) (N A) :=
  ⟨fun _ => Pasting.identity _,fun _ _ _ => rfl⟩
def via (f : Mor (N A) (N B')) {Y : PUnit → Pre (theta n)}
    (p : Family B'.val Y) : Family A.val Y := fun a => by cases a; exact f.seq (p .unit)

def Valid (M : Marks D A.val) (T : Pre (theta n))
    (r : ((N A).maps (restrict (site n) T)).obj 0) : Prop :=
  ∀ i v, M .unit i v → ∃ z, ConnectedBy (T.obj (D.high n i)) ((T.act (D.drop n i)).app z)
    ((r.val _).app (v,Pasting.Arrow.ident 0))

/-- The comparison is precomposition with the label and has image precisely
the full subspace of maps sending marked cells to components of degeneracies. -/
def Presents (M : Marks D A.val) {X : Pre (theta n)} (p : Mor (N A) (restrict (site n) X)) :=
  ∀ T : Pre (theta n), Theta.Direct.Segal T → Theta.Direct.Axes n T →
    ∃ (L : Pasting.Simp) (i : Pasting.Map L ((N A).maps (restrict (site n) T))),
      (∀ m, Function.Injective (@i.app m)) ∧
      (∀ {m} (r : ((N A).maps (restrict (site n) T)).obj m),
        (∃ b, i.app b = r) ↔ ∀ j : Fin (m+1),
          Valid M T (((N A).maps (restrict (site n) T)).act (Pasting.Arrow.pick j) r)) ∧
      ∃ f : Pasting.Map (X.maps T) L, HEquiv f ∧ f.thenMap i = Realization.pre p T ∧
        (∃ (R : Space (axes n)) (e : Mor (Rows T) R), Resolved e) ∧
        ∀ (R : Space (axes n)) (e : Mor (Rows T) R), Resolved e →
          HEquiv (projection A.val e) ∧ Comparison i (projection A.val e)

def Natural {X Y : Pre (theta n)} (p : Mor (N A) (restrict (site n) X))
    (q : Mor (N B') (restrict (site n) Y)) (f : Mor (N A) (N B')) (g : Transform X Y) :=
  ∀ T Z : Pre (theta n), ∀ k : Transform T Z, ∀ m (s : (Y.maps T).obj m),
    (Realization.pre p Z).app (((g.into T).app s).thenMap k) =
      (f.tensor _).seq (((Realization.pre q T).app s).seq (arrow (site n) k))

private def disks : Disks where
  high n i := (Theta.Disks.pair n i).high
  low n i := (Theta.Disks.pair n i).low
  drop n i := (Theta.Disks.pair n i).down
  first _ := rfl
  next _ _ := rfl
  base _ := rfl
  lower _ _ := rfl
  start _ := HEq.rfl
  lift _ _ := HEq.rfl

private def marks (U : Tower w S n) : Marks disks U := fun a => (U.marks a).has

private theorem records {U : Tower w S n} {Y : B → Pre (theta n)}
    (k : ∀ a, Theta.Direct.Models (Y a)) (q : Family U Y) (z : Tests U q) :
    Records disks U q (marks U) := by
  induction U with
  | last => trivial
  | step h L V ih =>
    rw [Tests] at z
    obtain ⟨_,r,e,t⟩ := z
    have c := Visible.model_rooms q k
    rw [Records]
    refine ⟨r,e,?_,ih c r t⟩
    rw [Visible.relation_eq _ c t]
    exact fun _ _ => Iff.rfl

private def mark (A : Source n) : Marks disks A.val := marks A.val
private def hom (f : Mor (N A) (N B')) (h : Keep mark f) :
    Marking.Hom (A.val.marks .unit) (B'.val.marks .unit) := ⟨f,h⟩

private theorem ok (A : Source n) : A.val.Recursive := Visible.admits.mp A.property

private theorem valid (A : Source n) (T : Pre (theta n))
    (r : ((N A).maps (restrict (site n) T)).obj 0) :
    ((A.val.marks .unit).valid T).has r ↔ Valid (mark A) T r := by
  rw [← Mor.plain_forget r]
  refine ((A.val.marks .unit).on_vertices (T := T) (Mor.forget r)).trans ?_
  exact forall_congr' fun i => forall_congr' fun v =>
    imp_congr_right fun _ => Visible.image_iff.symm

private theorem resolve (X : Pre (theta n)) (k : Outer.CompleteSegal X) :
    ∃ (R : Space (axes n)) (e : Mor (Rows X) R), Resolved e := by
  refine ⟨Ran.replace (Rows X),Ran.eta (Rows X),Ran.unit_id _,?_⟩
  intro A B i m w
  exact Ran.replaced (P := Rows X)
    (fun _ => object_kan k.fibrant.injective _) i m
    (fun x => Pasting.KanTest.vertical ((Pasting.weakMap_iff _).mp (w x)) (m x))

private theorem fibrant {e : Mor (Rows X) R} (r : Resolved e) : Fibrant R :=
  fun i m w => r.2 i m fun x =>
    (Pasting.weakMap_iff _).mpr (Pasting.KanTest.of_extension (m x) (w x))

private abbrev Shape (n : Nat) := Σ W : Wide (Rect.product n), Index W (site n)

private theorem shape_eq (n : Nat) :
    (⟨axes n,rho n⟩ : Shape n) = ⟨Rect.axes n,Rect.rho n⟩ := by
  induction n with
  | zero => rfl
  | succ n h =>
    exact congrArg (fun a : Shape n => (⟨Rect.inj a.1,Rect.next a.2⟩ : Shape (n+1))) h

private theorem space_equiv (U : Globular n) (k : Outer.CompleteSegal X)
    {e : Mor (Rows X) R} (r : Resolved e) : HEquiv (projection U e) := by
  have l : Fibrant R := fibrant r
  have z := Probes.object_kan l
  let test (s : Shape n) := HEquiv (Ran.coherent s.2 (U.nerve .unit) (restrict (site n) X))
  have a : HEquiv (Ran.coherent (rho n) (U.nerve .unit) (restrict (site n) X)) :=
    (congrArg test (shape_eq n)).mpr (Ran.rect_equiv n (U.nerve .unit) k.fibrant)
  rw [Ran.factors] at a
  apply HEquiv.cancel_right (Ran.inclusion (Grid U) l z)
  change HEquiv ((Ran.pullMap (rho n) _ (restrict (site n) X)).thenMap
    ((e.out (Grid U)).thenMap (Ran.asDerived _ R)))
  rw [Ran.after_out]
  exact a.comp (Ran.post_equiv (Grid U) (b := e) r.1
    (fun _ => object_kan k.fibrant.injective _) z)


private theorem compare {X Y : Pasting.Simp} {S : Pasting.Sub X} {f : Pasting.Map X Y}
    (s : Pasting.ComponentsOf.Closed S) (e : HEquiv f) : Comparison S.incl f := by
  let a := S.incl.thenMap f
  have d : ∀ {m} (x : X.obj m), a.saturation.has (f.app x) ↔ S.has x := by
    intro m x
    constructor
    · intro h
      have r := a.saturation.stable (Pasting.Arrow.pick 0) h
      rw [← f.natural] at r
      obtain ⟨z,u⟩ := Pasting.ComponentsOf.image_zero.mp r
      have p := e.one (x := z.val) (y := X.act (Pasting.Arrow.pick 0) x) u
      exact s (((X.quotient_zero _).trans (p.trans (X.quotient_zero _).symm)).trans
        (X.quotient.natural _ _)) z.property
    exact fun u => a.sat ⟨x,u⟩
  refine ⟨_,a.saturation.incl,_,fun _ _ _ h => Subtype.ext h,
    Pasting.ComponentsOf.equiv e s (Pasting.ComponentsOf.saturated a) d,rfl,?_⟩
  intro m r
  constructor
  · rintro ⟨z,rfl⟩ j
    obtain ⟨w,t⟩ := Pasting.ComponentsOf.image_zero.mp (a.saturation.stable (Pasting.Arrow.pick j) z.property)
    exact ⟨w,Pasting.connectedBy_iff.mpr t⟩
  intro h
  obtain ⟨z,g⟩ := h 0
  exact ⟨⟨_,a.reflects (Pasting.Arrow.pick 0) (Pasting.ComponentsOf.image_zero.mpr
    ⟨z,Pasting.connectedBy_iff.mp g⟩)⟩,rfl⟩

private theorem marking (A : Source n) : Presents (mark A) (A.val.label .unit) := by
  intro T s t
  have c := (Theta.Direct.complete_iff T).mp ⟨s,t⟩
  let M := A.val.marks .unit
  have z := Visible.own (ok A)
  have h := Visible.succeeds z.1 A.val.label z.2 .unit
  refine ⟨_,(M.valid T).incl,fun _ _ _ e => Subtype.ext e,?_,_,
    Realization.presents M T c,rfl,resolve T c,fun _ e l =>
      ⟨space_equiv A.val c l,compare (fun eq => M.components eq) (space_equiv A.val c l)⟩⟩
  intro m r
  have d : (∃ b, (M.valid T).incl.app b = r) ↔ (M.valid T).has r :=
    ⟨by rintro ⟨b,rfl⟩; exact b.property,fun e => ⟨⟨_,e⟩,rfl⟩⟩
  exact d.trans ((Visible.selected_all h c r).trans (forall_congr' fun _ =>
    (Visible.selected h c _).symm.trans (valid A T _)))

private theorem natural {X Y : Pre (theta n)} {p : Mor (N A) (restrict (site n) X)}
    {q : Mor (N B') (restrict (site n) Y)} {f : Mor (N A) (N B')} {g : Transform X Y}
    (e : p.seq (arrow (site n) g) = f.seq q) : Natural p q f g := by
  intro T Z k m s
  apply Mor.ext
  intro x j t
  exact congrArg (fun z => (k.val x).app ((s.val x).app (m := j) (z,t.2)))
    (congrArg (fun a => (Mor.val a x).app t.1) e)

private theorem detects (f : Mor (N A) (N B')) (h : Keep mark f) :
    Realization.Pointwise (Realization.send (hom f h)) ↔ Tests A.val (via f B'.val.label) := by
  let j : ∀ a, Transform (A.val.real a) (B'.val.real a) :=
    fun a => by cases a; exact Realization.send (hom f h)
  have e : (fun a => (A.val.label a).seq (arrow (site n) (j a))) = via f B'.val.label := by
    funext a
    cases a
    exact Realization.natural (hom f h)
  rw [← e,Visible.coherent _ B'.val.complete]
  apply Iff.trans _ (Rectangular.via_iff (U := A.val) B'.val.complete
    (Recognition.truncated (ok B')) j).symm
  exact ⟨fun t => ⟨ok A,fun a => by cases a; exact t⟩,fun t => t.2 .unit⟩

/-- Proposition 7.4. A single functorial choice of complete truncated
realizations satisfies the marked mapping comparison for every complete
target. The DK test asks for essential surjectivity on objects and each
successive hom, and bijectivity on the top fibres. -/
theorem proposition_7_4 (n : Nat) :
  ∃ (D : Disks) (M : ∀ A : Source n, Marks D A.val)
    (R : Source n → PUnit → Pre (theta n)) (p : ∀ A, Family A.val (R A))
    (send : ∀ {A B : Source n} (f : Mor (N A) (N B)), Keep M f →
      Transform (R A .unit) (R B .unit)),
    (∀ A : Source n, (∀ a, Theta.Direct.Models (R A a)) ∧ Tests A.val (p A) ∧
      Units A.val (p A) ∧ Records D A.val (p A) (M A) ∧ Presents (M A) (p A .unit)) ∧
    (∀ A, send (identity A) (fun _ _ h => h) = Transform.id _) ∧
    (∀ {A B C : Source n} (f : Mor (N A) (N B)) (g : Mor (N B) (N C))
      (a : Keep M f) (b : Keep M g), send (f.seq g) (fun i v h => b i _ (a i v h)) =
        (send f a).thenMap (send g b)) ∧
    ∀ {A B : Source n} (f : Mor (N A) (N B)) (a : Keep M f),
      (p A .unit).seq (arrow (site n) (send f a)) = f.seq (p B .unit) ∧
      Natural (p A .unit) (p B .unit) f (send f a) ∧
      ((∀ x, HEquiv ((send f a).val x)) ↔ Tests A.val (via f (p B))) := by
  refine ⟨disks,mark,fun A => A.val.real,fun A => A.val.label,
    fun f a => Realization.send (hom f a),?_,fun A => Realization.send_unit (A.val.marks .unit),
    fun f g a b => Realization.send_comp (hom f a) (hom g b),?_⟩
  · intro A
    obtain ⟨k,t⟩ := Visible.own (ok A)
    exact ⟨k,t,Visible.units_of_tests k _ t (fun e => False.elim e),
      records k _ t,marking A⟩
  intro A B f h
  have e := Realization.natural (hom f h)
  exact ⟨e,natural e,detects f h⟩
end
end WeakUnits.Geometry.MarkedSpaceTest
