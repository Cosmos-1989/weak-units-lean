module
public import WeakUnits.DirectModels
public import WeakUnits.DiagramInverses

@[expose] public section

/-! # Combining the weak comparisons into a single arrow of complete models -/

namespace WeakUnits.Theta.Positive.Rect.Direct
open Pasting (Arrow Simp Map HEquiv WeakMap StringDiagram)
open Multi
variable {C : Cat} {x y : C.Obj} {a m n : Nat} {Y : Pre (delta C)}
noncomputable section

open Ordinary (Zigzag Relative RelFun)
open Pasting (weakMap_detect cylinder_iff KanTest weakMap_iff)
open Site (object_kan)

theorem injective {U : (models n).Obj} : InjectiveFibrant U.val :=
  ((iterated_iff _).mp U.property.1).injective

theorem weak_iff {X Y : (models n).Obj} (f : (models n).Hom X Y) :
    (models n).weak f ↔ ∀ t, HEquiv (f.val t) :=
  forall_congr' fun t => weakMap_detect
    ((cylinder_iff _).mpr (object_kan (injective (U := X)) t))
    ((cylinder_iff _).mpr (object_kan (injective (U := Y)) t))

/-- Evaluation of a class of natural transformations at a shape. -/
theorem component {A B : Pre C} {p q : Transform A B}
    (e : (A.maps B).cls p.plain = (A.maps B).cls q.plain) (x : C.Obj) :
    Pasting.Homotopic (p.val x) (q.val x) :=
  let ev : Map (A.maps B) (Pasting.functions (A.obj x) (B.obj x)) :=
    ⟨fun v => v.val x,fun _ _ => rfl⟩
  Pasting.Functions.pathMap (congrArg ev.components e)

theorem inverse {A B : Pre C} (h : InjectiveFibrant A) (k : InjectiveFibrant B)
    {p : Transform A B} (w : ∀ x, HEquiv (p.val x)) :
    ∃ q : Transform B A, (∀ x, HEquiv (q.val x)) ∧
      (A.maps A).cls (p.thenMap q).plain = (A.maps A).cls (Transform.id _).plain ∧
      (B.maps B).cls (q.thenMap p).plain = (B.maps B).cls (Transform.id _).plain := by
  obtain ⟨s,e⟩ := (Entire.into_equiv w h).onto (Transform.id A).plain
  rw [← Transform.plain_forget s] at e
  have r : (B.maps B).cls ((Transform.forget s).thenMap p).plain =
      (B.maps B).cls (Transform.id _).plain :=
    (Entire.into_equiv w k).one (congrArg (p.out A).components e)
  exact ⟨Transform.forget s,fun x =>
    ⟨p.val x,component (p := (Transform.forget s).thenMap p) (q := Transform.id _) r x,
      component (p := p.thenMap (Transform.forget s)) (q := Transform.id _) e x⟩,e,r⟩

theorem reverse {X Y : (models n).Obj} (f : (models n).Hom X Y) (e : (models n).weak f) :
    ∃ g : (models n).Hom Y X, (models n).weak g := by
  obtain ⟨g,h,_⟩ := inverse (injective (U := X)) (injective (U := Y)) ((weak_iff f).mp e)
  exact ⟨g,(weak_iff (X := Y) (Y := X) _).mpr h⟩

/-- A zigzag on any index type gives an actual weak equivalence
between its endpoints at each object. Naturality is only asserted
for the original zigzag. -/
theorem single {I : Relative} {u v : RelFun I (models n)}
    (d : Zigzag u v) (i : I.Obj) :
    ∃ f : (models n).Hom (v.obj i) (u.obj i), (models n).weak f := by
  induction d with
  | step t => exact reverse _ (t.weak i)
  | refl u =>
    exact ⟨(models n).one _,fun _ => (weakMap_iff _).mpr
      (KanTest.of_equiv ⟨Pasting.identity _,.refl _,.refl _⟩)⟩
  | rev _ h =>
    obtain ⟨g,e⟩ := h
    exact reverse g e
  | join _ _ l r =>
    obtain ⟨a,h⟩ := l
    obtain ⟨b,k⟩ := r
    exact ⟨(models n).mul b a,fun t => (weakMap_iff _).mpr
      (KanTest.comp ((weakMap_iff _).mp (k t)) ((weakMap_iff _).mp (h t)))⟩

end
end WeakUnits.Theta.Positive.Rect.Direct
