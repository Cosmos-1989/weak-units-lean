module
public import WeakUnits.SimplicialReplacement
public import WeakUnits.SimplicialHomotopy

@[expose] public section

/-! # The Bousfield–Kan homotopy limit in first-vertex coordinates -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace String
variable (p : String J n)

def first := p.obj 0 (Nat.zero_le n)

def front (u : Arrow m n) : J.Hom p.first (p.res u).first :=
  p.hom 0 _ (Nat.zero_le _) (u.bound 0 (Nat.zero_le _))

theorem front_id : p.front (Arrow.ident n) = J.one p.first := p.unit 0 _

theorem front_mul (u : Arrow k m) (v : Arrow m n) :
    J.mul (p.front v) ((p.res v).front u) = p.front (u.comp v) := p.comp _ _ _ _ _ _

end String

/-- An n-string is evaluated in the space at its first vertex. Dropping
initial vertices requires transport along the initial segment. -/
structure Cone (P : Diagram J) (X : Simp) where
  val : ∀ {n} (p : String J n), X.obj n → (P.obj p.first).obj n
  natural : ∀ {m n} (u : Arrow m n) (p : String J n) (t : X.obj n),
    (P.obj p.first).act u (val p t) = (P.res (p.front u)).app (val (p.res u) (X.act u t))

namespace Cone

theorem ext {a b : Cone P X} (h : ∀ {n} (p : String J n) (t : X.obj n), a.val p t = b.val p t) :
    a = b := by
  cases a
  cases b
  cases funext fun n => funext fun p => funext (@h n p)
  rfl

def pre (a : Cone P X) (g : Map Y X) : Cone P Y where
  val p t := a.val p (g.app t)
  natural u p t := by rw [a.natural,g.natural]

end Cone

def Diagram.limit (P : Diagram J) : Simp where
  obj n := Cone P (simplex n)
  act u a := a.pre (simplexMap u)
  ident _ := rfl
  comp _ _ _ := rfl

def Diagram.reindex (P : Diagram J) (F : Fun K J) : Diagram K where
  obj a := P.obj (F.obj a)
  res f := P.res (F.map f)
  unit t := by rw [F.one]; exact P.unit t
  comp f g t := by rw [F.mul]; exact P.comp _ _ t

def Cone.restrict (a : Cone P X) (F : Fun K J) : Cone (P.reindex F) X where
  val p t := a.val (p.post F) t
  natural u p t := a.natural u (p.post F) t

def Diagram.restrict (P : Diagram J) (F : Fun K J) : Map P.limit (P.reindex F).limit :=
  ⟨fun a => a.restrict F,fun _ _ => rfl⟩

def simplexOf (t : X.obj n) : Map (simplex n) X :=
  ⟨fun u => X.act u t,fun u v => (X.comp u v t).symm⟩

def Cone.pack (a : Cone P X) : Map X P.limit where
  app t := a.pre (simplexOf t)
  natural u t := by
    apply Cone.ext
    intro m p v
    exact congrArg (a.val p) (X.comp v u t)

def Cone.unpack (b : Map X P.limit) : Cone P X where
  val p t := (b.app t).val p (Arrow.ident _)
  natural := by
    intro m n u p t
    refine ((b.app t).natural u p (Arrow.ident n)).trans ?_
    exact congrArg (fun d : Cone P (simplex m) =>
      (P.res (p.front u)).app (d.val (p.res u) (Arrow.ident m))) (b.natural u t).symm

theorem Cone.unpack_pack (a : Cone P X) : unpack a.pack = a :=
  ext fun p t => congrArg (a.val p) (X.ident t)

theorem Cone.pack_unpack (b : Map X P.limit) : (unpack b).pack = b :=
  Map.ext fun t => ext fun p v =>
    congrArg (fun d : Cone P (simplex _) => d.val p (Arrow.ident _)) (b.natural v t)

end WeakUnits.Bar
