module
public import WeakUnits.SimplicialLevels

@[expose] public section

/-! # Pointwise pullbacks of simplicial presheaves -/
namespace WeakUnits.Theta
variable {C : Cat} {X Y Z W : Pre C} {x y : C.Obj} {m n : Nat}

structure Pair (a : Transform X Z) (b : Transform Y Z) (x : C.Obj) (n : Nat) where
  left : (X.obj x).obj n
  right : (Y.obj x).obj n
  agree : (a.val x).app left = (b.val x).app right

namespace Pair
variable {a : Transform X Z} {b : Transform Y Z}

theorem ext {p q : Pair a b x n} (l : p.left = q.left) (r : p.right = q.right) : p = q := by
  cases p
  cases q
  cases l
  cases r
  rfl

def vertical (u : Pasting.Arrow m n) (p : Pair a b x n) : Pair a b x m where
  left := (X.obj x).act u p.left
  right := (Y.obj x).act u p.right
  agree := by rw [(a.val x).natural,(b.val x).natural,p.agree]

def horizontal (f : C.hom x y) (p : Pair a b y n) : Pair a b x n where
  left := (X.act f).app p.left
  right := (Y.act f).app p.right
  agree := by rw [a.natural,b.natural,p.agree]

end Pair

def pullback (a : Transform X Z) (b : Transform Y Z) : Pre C where
  obj x :=
    { obj := Pair a b x
      act := Pair.vertical
      ident := fun _ => Pair.ext ((X.obj _).ident _) ((Y.obj _).ident _)
      comp := fun u v _ => Pair.ext ((X.obj _).comp u v _) ((Y.obj _).comp u v _) }
  act f := ⟨Pair.horizontal f,fun u _ =>
    Pair.ext ((X.act f).natural u _) ((Y.act f).natural u _)⟩
  ident := fun _ => Pair.ext (X.ident _) (Y.ident _)
  comp := fun f g _ => Pair.ext (X.comp f g _) (Y.comp f g _)

namespace pullback
variable (a : Transform X Z) (b : Transform Y Z)

def fst : Transform (pullback a b) X where
  val _ := ⟨Pair.left,fun _ _ => rfl⟩
  natural _ _ := rfl

def snd : Transform (pullback a b) Y where
  val _ := ⟨Pair.right,fun _ _ => rfl⟩
  natural _ _ := rfl

theorem square : (fst a b).thenMap a = (snd a b).thenMap b :=
  Transform.ext fun _ _ p => Pair.agree p

theorem joint {u v : Transform W (pullback a b)}
    (l : u.thenMap (fst a b) = v.thenMap (fst a b))
    (r : u.thenMap (snd a b) = v.thenMap (snd a b)) : u = v :=
  Transform.ext fun x _ t => Pair.ext
    (congrArg (fun p => ((Transform.val p x).app t)) l)
    (congrArg (fun p => ((Transform.val p x).app t)) r)

def lift (u : Transform W X) (v : Transform W Y)
    (e : u.thenMap a = v.thenMap b) : Transform W (pullback a b) where
  val x :=
    { app := fun t => ⟨(u.val x).app t,(v.val x).app t,congrArg
          (fun p => ((Transform.val p x).app t)) e⟩
      natural := fun w t => Pair.ext ((u.val x).natural w t) ((v.val x).natural w t) }
  natural f t := Pair.ext (u.natural f t) (v.natural f t)

theorem universal (u : Transform W X) (v : Transform W Y)
    (e : u.thenMap a = v.thenMap b) :
    ∃ r : Transform W (pullback a b),
        r.thenMap (fst a b) = u ∧ r.thenMap (snd a b) = v ∧
        ∀ r' : Transform W (pullback a b),
          r'.thenMap (fst a b) = u → r'.thenMap (snd a b) = v → r' = r :=
  ⟨lift a b u v e,rfl,rfl,fun _ l r => joint a b l r⟩

end pullback
end WeakUnits.Theta
