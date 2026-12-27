module
public import WeakUnits.SmallGeneratedImage

@[expose] public section

/-! # Solving global extension problems from all small presheaf tests -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}

variable {B : Space.{u} n} {X : Space.{v} n}

def Solvable (P : Condition B X) : Prop :=
  ∀ (T : Space.{0} n) (s : Hom T B) (A : Part T) (u : Hom A.obj X),
    (∀ {p k} (x : A.obj.pt p k), P (s.app x.val) (u.app x)) →
    ∃ v : Hom T X, (incl A).comp v = u ∧ ∀ {p k} (x : T.pt p k), P (s.app x) (v.app x)

variable {P : Condition B X} {T : Space.{0} n}

namespace Partial

def pull (a : Partial P) (s : Hom T B) : Part T where
  has x := ∃ y, a.graph (s.app x) y
  stable := by
    rintro p q k l b u x ⟨y,h⟩
    rw [s.nat]
    exact ⟨_,a.stable b u h⟩

def read (a : Partial P) (s : Hom T B) : Hom (a.pull s).obj X where
  app x := x.property.choose
  nat b u x := a.unique ((a.pull s).obj.res b u x).property.choose_spec
    (by rw [show s.app ((a.pull s).obj.res b u x).val = B.res b u (s.app x.val) from s.nat b u _]
        exact a.stable b u x.property.choose_spec)

variable (a : Partial P) (s : Hom T B) (m : Mono s) (v : Hom T X)
    (ok : ∀ {p k} (x : T.pt p k), P (s.app x) (v.app x))
    (eq : (incl (a.pull s)).comp v = a.read s)

include eq in
theorem agree {t : T.pt p k} {y} (e : a.graph (s.app t) y) : v.app t = y :=
  let x : (a.pull s).obj.pt p k := ⟨t,_,e⟩
  (app_eq eq x).trans (a.unique x.property.choose_spec e)

def enlarge (m : Mono s) (ok : ∀ {p k} (x : T.pt p k), P (s.app x) (v.app x))
    (eq : (incl (a.pull s)).comp v = a.read s) : Partial P where
  graph {p k} x y := a.graph x y ∨ ∃ t : T.pt p k, s.app t = x ∧ v.app t = y
  unique := by
    rintro p k x y z (e|⟨u,rfl,rfl⟩) (h|⟨w,h,rfl⟩)
    · exact a.unique e h
    · subst x
      exact (a.agree s v eq e).symm
    · exact a.agree s v eq h
    exact congrArg v.app (m _ _ h).symm
  stable := by
    rintro p q k l b u x y (h|⟨t,rfl,rfl⟩)
    · exact .inl (a.stable b u h)
    exact .inr ⟨_,s.nat b u t,v.nat b u t⟩
  valid := by
    rintro p k x y (h|⟨t,rfl,rfl⟩)
    · exact a.valid h
    exact ok t

theorem total (l : Solvable P) (h : ∀ b, a.Le b → b.Le a) (x : B.pt p k) :
    ∃ y, a.graph x y := by
  obtain ⟨T,g,j,t,rfl⟩ := Image.generated x
  obtain ⟨v,e,z⟩ := l T g (a.pull g) (a.read g) (fun x => a.valid x.property.choose_spec)
  exact ⟨v.app t,h (a.enlarge g v j z e) (fun l => .inl l) (.inr ⟨t,rfl,rfl⟩)⟩


def start (A : Part B) (g : Hom A.obj X)
    (h : ∀ {p k} (x : A.obj.pt p k), P x.val (g.app x)) : Partial P where
  graph x y := ∃ a : A.has x, g.app ⟨x,a⟩ = y
  unique := by
    rintro _ _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
    rfl
  stable := by
    rintro p q k l b s x y ⟨a,rfl⟩
    exact ⟨A.stable b s a,g.nat b s ⟨x,a⟩⟩
  valid := by
    rintro _ _ x _ ⟨d,rfl⟩
    exact h ⟨x,d⟩

end Partial

theorem Solvable.large (l : Solvable P) (A : Part B) (g : Hom A.obj X)
    (h : ∀ {p k} (x : A.obj.pt p k), P x.val (g.app x)) :
    ∃ v : Hom B X, (incl A).comp v = g ∧ ∀ {p k} (x : B.pt p k), P x (v.app x) := by
  obtain ⟨a,e,j⟩ := (Partial.start A g h).maximal
  let v : Hom B X := {
    app := fun x => (a.total l j x).choose
    nat := fun b s x => a.unique (a.total l j _).choose_spec
      (a.stable b s (a.total l j x).choose_spec) }
  exact ⟨v,Hom.ext fun x => a.unique (a.total l j _).choose_spec (e ⟨x.property,rfl⟩),
    fun x => a.valid (a.total l j x).choose_spec⟩

theorem all_lifts {Y : Space.{w} n} {f : Hom X Y}
    (l : Right (fun _ => True) f) (A : Part B) : Lift A f := by
  intro a b e
  let P : Condition B X := fun x y => f.app y = b.app x
  have k : Solvable P := by
    intro T s U g h
    obtain ⟨v,d,u⟩ := l ⟨T,U⟩ trivial g (s.comp b) (Hom.ext h)
    exact ⟨v,d,fun x => app_eq u x⟩
  obtain ⟨v,d,u⟩ := k.large A a (fun x => app_eq e x)
  exact ⟨v,d,Hom.ext u⟩

end
end WeakUnits.Rezk.Kan
