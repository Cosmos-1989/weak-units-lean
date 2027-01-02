module
public import WeakUnits.VisibleCoherentLabels
public import WeakUnits.PureStrictMapping

@[expose] public section

/-! # Recognition for labels in the derived space of rectangular maps -/

namespace WeakUnits.Geometry.RecognitionSpace
open Theta Theta.Site Theta.Positive Cells Cells.Native Cells.Native.Recognition
open Cells.Native.Recognition.Visible (Path Tests Units Universal)
open Pasting (HEquiv WeakMap)
noncomputable section
/-- The product of injective simplex categories and its rectangular functor. -/
def axes : (n : Nat) → Wide (Rect.product n) :=
  Nat.rec (motive := fun n => Wide (Rect.product n)) (Wide.all _) (fun _ W => Rect.inj W)
def rho : (n : Nat) → Index (axes n) (site n) :=
  Nat.rec (motive := fun n => Index (axes n) (site n))
    ⟨⟨fun _ => (),fun _ => (),fun _ => rfl,fun _ _ => rfl⟩,fun _ => trivial⟩ (fun _ F => Rect.next F)
variable {n : Nat} {X : Pre (theta n)} {R : Space (axes n)}
abbrev Rows (X : Pre (theta n)) := (restrict (site n) X).pull (rho n)
abbrev Labels (U : Globular n) (X : Pre (theta n)) := Family U (fun _ => X)
abbrev Grid (U : Globular n) := (U.nerve .unit).pull (rho n)

/-- The arrows of the replacement are objectwise homotopy equivalences.
The target has the injective lifting property on all rectangular diagrams. -/
def Resolved (e : Mor (Rows X) R) : Prop :=
  (∀ x, HEquiv (e.val x)) ∧
  ∀ {A B : Space (axes n)} (i : Mor A B), (∀ x m, Function.Injective (@(i.val x).app m)) →
    (∀ x, WeakMap (i.val x)) → ∀ p : Mor A R, ∃ q : Mor B R, i.seq q = p

/-- Restrict a whole simplicial family to rectangles and apply the replacement. -/
def projection (U : Globular n) (e : Mor (Rows X) R) :
    Pasting.Map ((U.nerve .unit).maps (restrict (site n) X)) ((Grid U).maps R) :=
  ⟨fun f => (f.pull (rho n)).seq e,fun _ _ => rfl⟩

def Represents {U : Globular n} (e : Mor (Rows X) R) (q : Labels U X) (v : Mor (Grid U) R) :=
  Path (((q .unit).pull (rho n)).seq e) v

def Extends {U : Globular n} {Y : Pre (theta n)} (p : Labels U Y) (e : Mor (Rows X) R)
    (v : Mor (Grid U) R) (f : Transform Y X) :=
  Represents (U := U) e (fun a => (p a).seq (arrow (site n) f)) v

def Comparison {U : Globular n} {Y : Pre (theta n)} (p : Labels U Y) (e : Mor (Rows X) R)
    (v : Mor (Grid U) R) :=
  ∃ (f : Transform Y X) (g : Transform X Y),
    Extends p e v f ∧ (∀ x, HEquiv (f.val x)) ∧
    (∀ j : Transform Y X, Extends p e v j → Theta.Direct.Interval f j) ∧
    Theta.Direct.Interval (f.thenMap g) (Transform.id _) ∧
    Theta.Direct.Interval (g.thenMap f) (Transform.id _)

private theorem resolve (X : Pre (theta n)) (k : Theta.Direct.Models X) :
    ∃ (R : Space (axes n)) (e : Mor (Rows X) R), Resolved e := by
  refine ⟨Ran.replace (Rows X),Ran.eta (Rows X),Ran.unit_id _,?_⟩
  intro A B i m w
  exact Ran.replaced (P := Rows X)
    (fun _ => object_kan (Visible.complete k).fibrant.injective _) i m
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

private theorem space_equiv (U : Globular n) (k : Theta.Direct.Models X)
    {e : Mor (Rows X) R} (r : Resolved e) : HEquiv (projection U e) := by
  have l : Fibrant R := fibrant r
  have z := Probes.object_kan l
  let test (s : Shape n) := HEquiv (Ran.coherent s.2 (U.nerve .unit) (restrict (site n) X))
  have a : HEquiv (Ran.coherent (rho n) (U.nerve .unit) (restrict (site n) X)) :=
    (congrArg test (shape_eq n)).mpr (Ran.rect_equiv n (U.nerve .unit) (Visible.complete k).fibrant)
  rw [Ran.factors] at a
  apply HEquiv.cancel_right (Ran.inclusion (Grid U) l z)
  change HEquiv ((Ran.pullMap (rho n) _ (restrict (site n) X)).thenMap
    ((e.out (Grid U)).thenMap (Ran.asDerived _ R)))
  rw [Ran.after_out]
  exact a.comp (Ran.post_equiv (Grid U) (b := e) r.1
    (fun _ => object_kan (Visible.complete k).fibrant.injective _) z)

private theorem represent (U : Globular n) (k : Theta.Direct.Models X)
    {e : Mor (Rows X) R} (r : Resolved e) (v : Mor (Grid U) R) :
    ∃ q : Labels U X, Represents e q v := by
  obtain ⟨z,h⟩ := (space_equiv U k r).onto v.plain
  let q : Labels U X := fun a => by cases a; exact Mor.forget z
  refine ⟨q,(Visible.path_iff _ _ (fibrant r)).mpr ?_⟩
  change ((Grid U).maps R).cls ((projection U e).app (Mor.forget z).plain) = _
  rw [Mor.plain_forget]
  exact h

private theorem agrees {U : Globular n} (k : Theta.Direct.Models X)
    {e : Mor (Rows X) R} (r : Resolved e) {v : Mor (Grid U) R}
    {p q : Labels U X} (d : Represents e q v) : Represents e p v ↔ Path (p .unit) (q .unit) := by
  rw [Visible.paths (Visible.complete k)]
  have w := (Visible.path_iff _ _ (fibrant r)).mp d
  refine (Visible.path_iff _ _ (fibrant r)).trans ⟨fun h => ?_,fun h => ?_⟩
  · exact (space_equiv U k r).one (x := (p .unit).plain) (y := (q .unit).plain) (h.trans w.symm)
  exact (congrArg (projection U e).components h).trans w

private theorem invariant {U : Globular n} (k : Theta.Direct.Models X)
    {q p : Labels U X} (h : Path (q .unit) (p .unit)) : Tests U q ↔ Tests U p := by
  have c := Visible.complete k
  rw [Visible.coherent q (fun _ => c),Visible.coherent p (fun _ => c)]
  apply Rectangular.invariant (fun _ => c)
  apply (Rectangular.restrict_iff (fun _ => c)).mpr
  intro a
  cases a
  exact (Visible.paths c _ _).mp h

private theorem realization (U : Globular n) :
    ∃ (Z : Pre (theta n)) (p : Labels U Z), U.Recursive → Theta.Direct.Models Z ∧ Tests U p := by
  refine ⟨U.real .unit,?_⟩
  unfold Labels
  have h : (fun _ : PUnit => U.real .unit) = U.real := funext fun x => by cases x; rfl
  rw [h]
  exact ⟨U.label,fun r => ⟨(Visible.own r).1 .unit,(Visible.own r).2⟩⟩

private theorem comparison {U : Globular n} (k : Theta.Direct.Models X)
    {e : Mor (Rows X) R} (r : Resolved e) {v : Mor (Grid U) R}
    {q : Labels U X} (d : Represents e q v) (a : Tests U q)
    (Y : Pre (theta n)) (l : Theta.Direct.Models Y) (p : Labels U Y) (b : Tests U p) :
    Comparison p e v := by
  obtain ⟨f,g,u,_,i,j⟩ := Visible.compare U (fun _ => l) (fun _ => k) p q b a .unit
  let w : Labels U X := fun x => (p x).seq (arrow (site n) f)
  have ef : Represents e w v := (agrees k r d).mpr u
  refine ⟨f,g,ef,fun x => ⟨g.val x,.step (i.choose x),.step (j.choose x)⟩,?_,i,j⟩
  intro m hm
  apply ((Visible.lifts U (fun _ => l) p b .unit X k.1 k.2.1).2 f m).mpr
  exact (agrees k r (p := w) (q := fun x => (p x).seq (arrow (site n) m)) hm).mp ef

/-- Lemma 8.1. Choose one realization and its label before the target.
The coherent label has a strict representative, with component tests
independent of that choice. Passing these tests gives recursive unit
laws, the marked mapping property and a unique comparison up to homotopy
extending the given coherent label. -/
theorem lemma_8_1 (n : Nat) (U : Globular n) :
  ∃ (Z : Pre (theta n)) (b : Labels U Z),
  ∀ X : Pre (theta n), Theta.Direct.Models X →
    (∃ (R : Space (axes n)) (e : Mor (Rows X) R), Resolved e) ∧
    ∀ (R : Space (axes n)) (e : Mor (Rows X) R), Resolved e →
      HEquiv (projection U e) ∧
      ∀ v : Mor (Grid U) R,
        (∃ q : Labels U X, Represents e q v) ∧
        ∀ q : Labels U X, Represents e q v →
          (∀ p : Labels U X, Represents e p v → Path (q .unit) (p .unit) ∧
            (Tests U q ↔ Tests U p)) ∧
          (Tests U q → Units U q ∧ Universal (q .unit) ∧
            Theta.Direct.Models Z ∧ Tests U b ∧ Units U b ∧ Universal (b .unit) ∧
            Comparison b e v ∧
            ∀ Y : Pre (theta n), Theta.Direct.Models Y → ∀ p : Labels U Y, Tests U p →
              Comparison p e v) := by
  obtain ⟨Z,b,h⟩ := realization U
  refine ⟨Z,b,?_⟩
  intro X k
  refine ⟨resolve X k,?_⟩
  intro R e r
  refine ⟨space_equiv U k r,fun v => ⟨represent U k r v,?_⟩⟩
  intro q d
  constructor
  · intro p t
    have b := (agrees k r t).mp d
    exact ⟨b,invariant k b⟩
  intro a
  obtain ⟨l,t⟩ := h (Visible.displayed U (fun _ => k) q a).1
  exact ⟨Visible.units U X k q a,Visible.lemma_8_1 U (fun _ => k) q a .unit,l,t,
    Visible.units U Z l b t,Visible.lemma_8_1 U (fun _ => l) b t .unit,
    comparison k r d a Z l b t,comparison k r d a⟩
end
end WeakUnits.Geometry.RecognitionSpace
