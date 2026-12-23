module
public import WeakUnits.IndexedTarget

@[expose] public section

/-! # The two-variable diagram of section spaces -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}

variable {L M N : Source J C} {T R S : Target J C} {K : Simp} {U V : Sub K}

def labels (A : SetPre C) (Y : Pre C) : Simp where
  obj n := Site.NatMap A (Y.level n)
  act u f := f.seq (Y.operator u)
  ident _ := Site.NatMap.ext fun _ => (Y.obj _).ident _
  comp u v _ := Site.NatMap.ext fun _ => (Y.obj _).comp u v _

def along {A B : SetPre C} (i : Site.NatMap A B) (Y : Pre C) :
    Map (labels B Y) (labels A Y) :=
  ⟨fun t => i.seq t,fun _ _ => rfl⟩

def pair (M : Source J C) (T : Target J C) : Bifunctor J where
  obj a b := labels (M.obj b) (T.obj a)
  res i j := ⟨fun {n} t => ((M.res j).seq t).seq ((T.res i).level n),
    fun v _ => Site.NatMap.ext fun _ => ((T.res i).val _).natural v _⟩
  unit t := Site.NatMap.ext fun s => (T.one _).trans (congrArg t.app (M.one s))
  comp := by
    intro a b x y d e n u v i j t
    apply Site.NatMap.ext
    intro l s
    exact (T.mul u i _).trans
      (congrArg ((T.res (J.mul u i)).val l).app (congrArg t.app (M.mul j v s)))

def restrict (i : SourceMap L M) (T : Target J C) : (pair M T).NatMap (pair L T) where
  val a b := along (i.val b) (T.obj a)
  natural f g t := Site.NatMap.ext fun s =>
    congrArg ((T.res f).val _).app (congrArg t.app (i.natural g s).symm)

/-- A strict family defined on the indicated simplicial parameter. -/
structure Family (M : Source J C) (T : Target J C) (U : Sub K) where
  val : ∀ a, PartialMap U (labels (M.obj a) (T.obj a))
  natural : ∀ {a b n x} (i : J.Hom a b) (t : K.obj n) (h : U.has t) (s : (M.obj b).obj x),
    ((val a).val t h).app ((M.res i).app s) =
      ((T.res i).val x).app (((val b).val t h).app s)

namespace Family

theorem ext {d e : Family M T U} (k : ∀ a {n} (t : K.obj n) h, (d.val a).val t h =
    (e.val a).val t h) : d = e := by
  have l := funext fun a => Pasting.PartialMap.ext (f := d.val a) (g := e.val a) (k a)
  cases d
  cases e
  cases l
  rfl

def sub (d : Family M T V) (v : Pasting.Below U V) : Family M T U :=
  ⟨fun a => (d.val a).restr v,fun i t h s => d.natural i t (v t h) s⟩

def pre (d : Family M T U) (i : SourceMap L M) : Family L T U :=
  ⟨fun a => (d.val a).post (along (i.val a) _),fun f t h s =>
    (congrArg ((d.val _).val t h).app (i.natural f s)).trans (d.natural f _ _ _)⟩

def post (d : Family M T U) (u : Change T R) : Family M R U where
  val a :=
    ⟨fun {n} t h => ((d.val a).val t h).seq ((u.val a).level n),fun v t h =>
      Site.NatMap.ext fun s => (congrArg ((u.val a).val _).app
        (congrArg (fun r => Site.NatMap.app r s) ((d.val a).natural v t h))).trans
          (((u.val a).val _).natural v _)⟩
  natural f t h s :=
    (congrArg ((u.val _).val _).app (d.natural f t h s)).trans (u.natural _ _)

end Family
end WeakUnits.Theta.Indexed
