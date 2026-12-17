module
public import WeakUnits.JoinExtension

@[expose] public section

/-!
# From a factor contraction to a contraction of all simplicial tests

The comparison cylinder deforms onto the categorical join. Contracting
either factor makes every simplicial map from the punctured total nerve
to a Kan test target homotopic to a constant. The target and map are
arbitrary. This is the weak contractibility test, without a claim of
an order homotopy on the punctured total category itself.
-/
namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve WeakUnits.Relative
open WeakUnits.Relative.Terminal
open WeakUnits.Subdivision (identity)
variable {A B C D : Thin} {X K : Space}

/-- A direct contraction of a thin category by natural transformations. -/
def Contracts (A : Thin) : Prop :=
  ∃ x : A.Obj, Zigzag (identity A) (constant A (Y := A) x)

def sumLe (A B : Thin) : Sum A.Obj B.Obj → Sum A.Obj B.Obj → Prop
  | .inl a,.inl b => A.le a b
  | .inl _,.inr _ => True
  | .inr _,.inl _ => False
  | .inr a,.inr b => B.le a b

/-- The categorical join with a unique arrow from every left vertex
to every right vertex. Neither side needs to have any objects. -/
def sum (A B : Thin) : Thin where
  Obj := Sum A.Obj B.Obj
  le := sumLe A B
  refl x := by cases x <;> first | exact A.refl _ | exact B.refl _
  trans := by
    intro x y z h e
    cases x <;> cases y <;> cases z <;> simp only [sumLe] at * <;>
      first | contradiction | exact True.intro | exact A.trans h e | exact B.trans h e

def mapSum (f : Map A A) (g : Map B B) : Map (sum A B) (sum A B) where
  app := Sum.map f.app g.app
  mono := by
    intro x y h
    change sumLe A B x y at h
    cases x <;> cases y <;> simp only [sumLe] at h <;>
      first | contradiction | exact True.intro | exact f.mono h | exact g.mono h

theorem moveLeft {f g : Map A A} (z : Zigzag f g) (B : Thin) :
    Zigzag (mapSum f (identity B)) (mapSum g (identity B)) := by
  induction z with
  | up e =>
    apply Zigzag.up
    intro x
    cases x with
    | inl a => exact e a
    | inr b => exact B.refl b
  | reverse _ ih => exact ih.reverse
  | join _ _ ih jh => exact ih.join jh

theorem moveRight {f g : Map B B} (z : Zigzag f g) (A : Thin) :
    Zigzag (mapSum (identity A) f) (mapSum (identity A) g) := by
  induction z with
  | up e =>
    apply Zigzag.up
    intro x
    cases x with
    | inl a => exact A.refl a
    | inr b => exact e b
  | reverse _ ih => exact ih.reverse
  | join _ _ ih jh => exact ih.join jh

theorem contract_sum (h : Contracts A ∨ Contracts B) : Contracts (sum A B) := by
  have idSum : identity (sum A B) = mapSum (identity A) (identity B) := by
    apply map_eq
    intro x
    cases x <;> rfl
  rw [Contracts,idSum]
  rcases h with ⟨x,e⟩|⟨x,e⟩
  · refine ⟨Sum.inl x,(moveLeft e B).join (.reverse (.up ?_))⟩
    intro t
    cases t with
    | inl => exact A.refl _
    | inr => exact True.intro
  · refine ⟨Sum.inr x,(moveRight e A).join (.up ?_)⟩
    intro t
    cases t with
    | inl => exact True.intro
    | inr => exact B.refl _

theorem pre {f g : Map A B} (z : Zigzag f g) (d : Map C A) :
    Zigzag (thenMap d f) (thenMap d g) := by
  induction z with
  | up e => exact .up (fun _ => e _)
  | reverse _ ih => exact ih.reverse
  | join _ _ ih jh => exact ih.join jh

namespace Diagram
open Pt
variable (F : Diagram A B)

def project : Map F.cylinder (sum A B) where
  app
    | root a => .inl a
    | slot b _ => .inr b
    | cap b => .inr b
  mono := by
    intro x y h
    change F.related x y at h
    cases x <;> cases y <;> simp only [related] at h <;>
      first | contradiction | exact True.intro | exact h | exact h.choose

def roof : Map (sum A B) F.cylinder where
  app
    | .inl a => root a
    | .inr b => cap b
  mono := by
    intro x y h
    cases x <;> cases y <;> exact h

theorem retraction : thenMap F.roof F.project = identity (sum A B) := by
  apply map_eq
  intro x
  cases x <;> rfl

theorem deformation : Below (identity F.cylinder) (thenMap F.project F.roof) := by
  intro x
  cases x with
  | root a => exact A.refl a
  | slot b _ => exact B.refl b
  | cap b => exact B.refl b

theorem contract (h : Contracts A ∨ Contracts B) : Contracts F.cylinder := by
  obtain ⟨v,p⟩ := contract_sum h
  exact ⟨F.roof.app v,(Zigzag.up F.deformation).join (whisker (pre p F.project) F.roof)⟩

def inject : Map F.groth F.cylinder := incl _ _

/-- The map from the punctured Grothendieck construction to the
categorical join, collapsing every nonexceptional fibre. -/
def collapse : Map F.groth (sum A B) := thenMap F.inject F.project

end Diagram

/-- A map out of the ordinary nerve into a simplicial set. -/
structure Test (C : Thin) (K : Space) where
  run : ∀ {n}, Simplex C n → K.obj n
  nat : ∀ {m n} (a : Op m n) (s : Simplex C n),
    K.pull a (run s) = run (thenMap a s)

namespace Test

def along (f : Test C K) (u : Map D C) : Test D K :=
  ⟨fun s => f.run (thenMap s u),fun a _ => f.nat a _⟩

theorem ext {f g : Test C K} (e : ∀ {n} (s : Simplex C n), f.run s = g.run s) : f = g := by
  cases f
  cases g
  dsimp only at e
  cases funext fun n => funext (@e n)
  rfl

structure Cylinder (f g : Test C K) where
  hom : ∀ {n}, Simplex C n → Simplex interval n → K.obj n
  nat : ∀ {m n} (a : Op m n) (s : Simplex C n) (t : Simplex interval n),
    K.pull a (hom s t) = hom (thenMap a s) (thenMap a t)
  first : ∀ {n} (s : Simplex C n), hom s (endpoint n false) = f.run s
  last : ∀ {n} (s : Simplex C n), hom s (endpoint n true) = g.run s

inductive Moves : Test C K → Test C K → Prop
  | step {f g} : Cylinder f g → Moves f g
  | rev {f g} : Moves f g → Moves g f
  | join {f g h} : Moves f g → Moves g h → Moves f h

theorem zig (f : Test C K) {a b : Map D C} (z : Zigzag a b) :
    Moves (f.along a) (f.along b) := by
  induction z with
  | up i =>
    exact .step ⟨fun s t => f.run (interpolate i s t),fun a _ _ => f.nat a _,
      fun _ => rfl,fun _ => rfl⟩
  | reverse _ ih => exact .rev ih
  | join _ _ ih jh => exact .join ih jh

theorem Moves.precomp (d : Map D C) {f g : Test C K} (p : Moves f g) :
    Moves (f.along d) (g.along d) := by
  induction p with
  | step h =>
    exact .step ⟨fun s t => h.hom (thenMap s d) t,fun a _ _ => h.nat a _ _,
      fun s => h.first _,fun s => h.last _⟩
  | rev _ ih => exact .rev ih
  | join _ _ ih jh => exact .join ih jh

/-- A map factoring through the terminal simplicial set. -/
def const (C : Thin) (x : K.obj 0) : Test C K where
  run {n} _ := K.pull (constant (ordinal n) (Y := ordinal 0) (0 : Fin 1)) x
  nat _ _ := K.comp _ _ _

end Test

def Point : Space where
  obj _ := Unit
  pull _ _ := ()
  unit _ := rfl
  comp _ _ _ := rfl

def emptyPart : Part Point := ⟨fun _ => False,fun _ _ e => e⟩

namespace Diagram
variable (F : Diagram A B)

theorem test_extend (ord : FiniteOrder B) (kan : Kan K) (f : Test F.groth K) :
    ∃ g : Test F.cylinder K, g.along F.inject = f := by
  let a : Label (F.old (fun _ => False)) emptyPart K :=
    ⟨fun s _ h => f.run (factor s (h.resolve_right id)), fun u _ _ _ => f.nat u _⟩
  obtain ⟨w,e⟩ := F.extend ord kan a
  let g : Test F.cylinder K :=
    ⟨fun s => w.val s () (.inl fun _ => trivial),fun u s => w.nat u s () _⟩
  refine ⟨g,Test.ext ?_⟩
  intro n s
  exact (e (thenMap s F.inject) () (.inl (fun i => (s.app i).property))
    (.inl (fun _ => trivial))).symm

theorem null (ord : FiniteOrder B) (h : Contracts A ∨ Contracts B)
    (kan : Kan K) (f : Test F.groth K) :
    ∃ x : K.obj 0, Test.Moves f (Test.const F.groth x) := by
  obtain ⟨w,rfl⟩ := F.test_extend ord kan f
  obtain ⟨v,z⟩ := F.contract h
  let x := w.run (constant (ordinal 0) v)
  have eq : Test.const F.groth x = w.along (constant F.groth v) :=
    Test.ext fun _ => w.nat _ _
  exact ⟨x,eq.symm ▸ (w.zig (pre z F.inject))⟩

end Diagram
end WeakUnits.Join
