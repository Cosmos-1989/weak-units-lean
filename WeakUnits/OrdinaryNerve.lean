module
public import WeakUnits.Ordinary
public import WeakUnits.TrivialFibrations

@[expose] public section

/-! # Strings in a small category and their simplex operators -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

def ident (J : Category.{0,0}) : Fun J J :=
  ⟨id,fun f => f,fun _ => rfl,fun _ _ => rfl⟩

def seq (F : Fun J K) (G : Fun K L) : Fun J L where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  one _ := by rw [F.one,G.one]
  mul _ _ := by rw [F.mul,G.mul]

theorem fun_ext {F G : Fun J K} (a : ∀ x, F.obj x = G.obj x)
    (b : ∀ x y (f : J.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F
  cases G
  dsimp at a b
  cases funext a
  cases funext fun x => funext fun y => funext fun f => eq_of_heq (b x y f)
  rfl

structure String (J : Category.{0,0}) (n : Nat) where
  obj : ∀ i, i ≤ n → J.Obj
  hom : ∀ i j (a : i ≤ j) (b : j ≤ n), J.Hom (obj i (Nat.le_trans a b)) (obj j b)
  unit : ∀ i a, hom i i (Nat.le_refl _) a = J.one (obj _ a)
  comp : ∀ i j k (a : i ≤ j) (b : j ≤ k) (c : k ≤ n),
    J.mul (hom i j a (Nat.le_trans b c)) (hom j k b c) = hom i k (Nat.le_trans a b) c

namespace String

theorem ext {p q : String J n} (e : ∀ i h, p.obj i h = q.obj i h)
    (u : ∀ i j a b, HEq (p.hom i j a b) (q.hom i j a b)) : p = q := by
  cases p
  cases q
  dsimp at e u
  cases funext fun i => funext (e i)
  cases funext fun i => funext fun j => funext fun a => funext fun b => eq_of_heq (u i j a b)
  rfl

def const (v : J.Obj) (n) : String J n where
  obj _ _ := v
  hom _ _ _ _ := J.one v
  unit _ _ := rfl
  comp _ _ _ _ _ _ := J.left _

def res (p : String J n) (u : Arrow m n) : String J m where
  obj i h := p.obj _ (u.bound i h)
  hom i j a b := p.hom _ _ (u.mono i j _ _ a) (u.bound j b)
  unit i a := p.unit _ (u.bound i a)
  comp _ _ _ _ _ _ := p.comp _ _ _ _ _ _

def post (p : String J n) (F : Fun J K) : String K n where
  obj i h := F.obj (p.obj i h)
  hom i j a b := F.map (p.hom i j a b)
  unit i h := by rw [p.unit,F.one]
  comp _ _ _ _ _ _ := by rw [← F.mul,p.comp]

theorem post_const (v : J.Obj) (n) (F : Fun J K) :
    (const (J := J) v n).post F = const (F.obj v) n :=
  ext (fun _ _ => rfl) (fun _ _ _ _ => heq_of_eq (F.one v))

end String

def nerve (J : Category.{0,0}) : Simp where
  obj := String J
  act u p := p.res u
  ident _ := rfl
  comp _ _ _ := rfl

def induced (F : Fun J K) : Map (nerve J) (nerve K) :=
  ⟨fun p => p.post F,fun _ _ => rfl⟩

end WeakUnits.Bar
