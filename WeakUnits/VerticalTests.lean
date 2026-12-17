module
public import WeakUnits.VerticalSimp

@[expose] public section

/-! # The vertical Kan test for monomorphisms

For a subobject A of a simplicial set X the test is extension to
X × Z from (A × Z) ∪ (X × W) for every pair W ⊆ Z and every Kan
target. Equivalently the restriction of maps into such a target
has lifts against all monomorphisms. We use this criterion on the
image of a map only together with degreewise injectivity.
-/
namespace WeakUnits.Vertical
open Relative Relative.Terminal CutMaps.Nerve
variable {X Z K : Space} {A : Part X} {W : Part Z}

structure Partial (A : Part X) (K : Space) where
  val : ∀ {n} (x : X.obj n), A.holds x → K.obj n
  nat : ∀ {m n} (u : Op m n) (x : X.obj n) (h : A.holds x),
    K.pull u (val x h) = val (X.pull u x) (A.stable u _ h)

def Extends (A : Part X) (K : Space) :=
  ∀ p : Partial A K, ∃ f : ∀ {n}, X.obj n → K.obj n,
    (∀ {m n} (u : Op m n) (x : X.obj n), K.pull u (f x) = f (X.pull u x)) ∧
    (∀ {n} (x : X.obj n) (h : A.holds x), f x = p.val x h)

def product (X Z : Space) : Space where
  obj n := X.obj n × Z.obj n
  pull u t := (X.pull u t.1,Z.pull u t.2)
  unit t := Prod.ext (X.unit t.1) (Z.unit t.2)
  comp u v t := Prod.ext (X.comp u v t.1) (Z.comp u v t.2)

def box (A : Part X) (W : Part Z) : Part (product X Z) where
  holds t := A.holds t.1 ∨ W.holds t.2
  stable u _ h := h.imp (A.stable u _) (W.stable u _)

def Anodyne (A : Part X) : Prop :=
  ∀ {K Z : Space} {W : Part Z}, Join.Kan K → Extends (box A W) K

theorem Anodyne.change {B : Part X} (a : Anodyne A)
    (h : ∀ {n} (x : X.obj n), A.holds x ↔ B.holds x) : Anodyne B := by
  have e : A = B := by
    cases A
    cases B
    cases funext fun n => funext fun x => propext (@h n x)
    rfl
  subst B
  exact @a

theorem Anodyne.plain (a : Anodyne A) (k : Join.Kan K) : Extends A K := by
  let pt : Space := ⟨fun _ => Unit,fun _ => id,fun _ => rfl,fun _ _ _ => rfl⟩
  let none : Part pt := ⟨fun _ => False,fun _ _ h => h⟩
  intro p
  obtain ⟨f,g,h⟩ := a (W := none) k
    ⟨fun x u => p.val _ (u.resolve_right id),fun u x _ => p.nat u x.1 _⟩
  exact ⟨fun x => f (x,()),fun u x => g u (x,()),fun x t => h (x,()) (.inl t)⟩

/-- A deformation of the pair, ending at its identity. -/
structure Slide (A : Part X) where
  run : ∀ {n}, X.obj n → Simplex interval n → X.obj n
  nat : ∀ {m n} (u : Op m n) (x : X.obj n) t,
    X.pull u (run x t) = run (X.pull u x) (CutMaps.thenMap u t)
  land : ∀ {n} (x : X.obj n), A.holds (run x (endpoint n false))
  stay : ∀ {n} (x : X.obj n) t, A.holds x → A.holds (run x t)
  finish : ∀ {n} (x : X.obj n), run x (endpoint n true) = x

namespace Slide
variable (s : Slide A)

def tensor (W : Part Z) : Slide (box A W) where
  run t i := (s.run t.1 i,t.2)
  nat u t i := Prod.ext (s.nat u t.1 i) rfl
  land t := .inl (s.land t.1)
  stay t i h := h.imp_left (s.stay t.1 i)
  finish t := Prod.ext (s.finish t.1) rfl

include s in
theorem extend (k : Join.Kan K) : Extends A K := by
  intro p
  have eq {n} {x y : X.obj n} (h : A.holds x) (g : A.holds y) (e : x = y) :
      p.val x h = p.val y g := by subst y; rfl
  let a {n} (x : X.obj n) := p.val _ (s.land x)
  let b {n} (x : X.obj n) (h : A.holds x) (t : Simplex interval n) := p.val _ (s.stay x t h)
  obtain ⟨H,nh,hH,_⟩ := k false X A a b
    (fun u x => (p.nat u _ _).trans (eq _ _ (s.nat u x (endpoint _ false))))
    (fun u x _ t => (p.nat u _ _).trans (eq _ _ (s.nat u x t))) (fun _ _ => rfl)
  exact ⟨fun x => H x (endpoint _ true),fun u x => nh u x _,
    fun x h => (hH x h _).trans (eq _ _ (s.finish x))⟩

include s in
theorem anodyne : Anodyne A := fun {_ _ W} k => (s.tensor W).extend k

end Slide
end WeakUnits.Vertical

namespace WeakUnits.Theta
open Pasting
variable {C : Cat}

def VerticalTest {X Y : Simp} (f : Map X Y) := Vertical.Anodyne f.range.asPart

/-- Right lifting against objectwise trivial monomorphisms, using the Kan test. -/
def InjectiveFibrant (T : Pre C) : Prop := InjectiveFor VerticalTest T

end WeakUnits.Theta
