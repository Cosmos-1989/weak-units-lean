module
public import WeakUnits.PullbackHorn

@[expose] public section

/-! # Families of maps on the fibres of a simplicial map -/
namespace WeakUnits.Pasting.Frobenius
open Theta (times)
open Cylinder (const)
open PathObject Horn
open Fillers (inc)
noncomputable section
variable {A B C T E X Y Z : Simp} {U R : Sub T} {n m k : Nat}
variable (p : Map E B)

structure Operation (p : Map E B) (X : Simp) (n : Nat) where
  base : B.obj n
  val : ∀ {m} (f : Arrow m n) (x : E.obj m), B.act f base = p.app x → X.obj m
  natural : ∀ {k m} (f : Arrow k m) (j : Arrow m n) (x : E.obj m) h e,
    val (f.comp j) (E.act f x) h = X.act f (val j x e)

theorem Operation.ext {p : Map E B} {a b : Operation p X n} (l : a.base = b.base)
    (r : ∀ {m} (f : Arrow m n) x h k, a.val f x h = b.val f x k) : a = b := by
  cases a
  cases b
  cases l
  have w := funext fun m => funext fun f => funext fun x => funext fun e => @r m f x e e
  dsimp at w
  cases w
  rfl

def face (u : Arrow m n) (a : Operation p X n) : Operation p X m where
  base := B.act u a.base
  val f x h := a.val (f.comp u) x ((B.comp _ _ _).symm.trans h)
  natural f j x _ _ := a.natural f (j.comp u) x _ _

def dep (X : Simp) : Simp where
  obj := Operation p X
  act f := face p f
  ident _ := Operation.ext (B.ident _) (fun _ _ _ _ => rfl)
  comp f g _ := Operation.ext (B.comp f g _) (fun _ _ _ _ => rfl)

def proj (X : Simp) : Map (dep p X) B := ⟨Operation.base,fun _ _ => rfl⟩

def applyMap (q : Map X Y) : Map (dep p X) (dep p Y) where
  app z := ⟨z.base,fun f x h => q.app (z.val f x h),
    fun u j x h e => (congrArg q.app (z.natural u j x h e)).trans (q.natural u _)⟩
  natural _ _ := rfl

variable {p}
def Operation.here (a : Operation p X n) (x : E.obj n) (h : a.base = p.app x) : X.obj n :=
  a.val (Arrow.ident n) x ((B.ident _).trans h)

theorem Operation.value_eq {s t : Operation p X n} (a : s = t) (x : E.obj n) h k :
    s.here x h = t.here x k := by cases a; rfl

theorem Operation.at_face (a : Operation p X n) (f : Arrow m n) (x : E.obj n) h k :
    a.val f (E.act f x) h = X.act f (a.here x k) :=
  a.natural f (Arrow.ident n) x h ((B.ident _).trans k)

end
end WeakUnits.Pasting.Frobenius
