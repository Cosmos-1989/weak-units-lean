module
public import WeakUnits.CartesianFibres
public import WeakUnits.EndKan
public import WeakUnits.InvariantEnd

@[expose] public section

/-! # Coherent limits commute with pullbacks of simplicial diagrams -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

variable {S : Diagram J}
open Pasting.Fork (Pair)

theorem limit_kan (k : ∀ x, KanObject (P.obj x)) : KanObject P.limit :=
  KanFibration.domain (TrivialFibration.kan P.asEnd.trivial) (Bifunctor.kan (fun x _ => k x))

namespace NatMap
variable (a : NatMap P R) (b : NatMap Q R)

def pullback : Diagram J where
  obj j := Fork.obj (a.val j) (b.val j)
  res f :=
    { app := fun t => ⟨(P.res f).app t.fst,(Q.res f).app t.snd,
        (a.natural f _).trans ((congrArg (R.res f).app t.meet).trans (b.natural f _).symm)⟩
      natural := fun u t => Pair.ext ((P.res f).natural u t.fst) ((Q.res f).natural u t.snd) }
  unit t := Pair.ext (P.unit t.fst) (Q.unit t.snd)
  comp f g t := Pair.ext (P.comp f g t.fst) (Q.comp f g t.snd)

def fst : NatMap (pullback a b) P := ⟨fun _ => Fork.first _ _,fun _ _ => rfl⟩
def snd : NatMap (pullback a b) Q := ⟨fun _ => Fork.last _ _,fun _ _ => rfl⟩

def cut : SimpIso (pullback a b).limit (Fork.obj a.onLimit b.onLimit) where
  to := Fork.pair (fst a b).onLimit (snd a b).onLimit
    (fun t => Cone.ext fun p v => (t.val p v).meet)
  inv :=
    { app := fun t =>
        { val := fun p v => ⟨t.fst.val p v,t.snd.val p v,
            congrArg (fun d : Cone R (simplex _) => d.val p v) t.meet⟩
          natural := fun u p v => Pair.ext (t.fst.natural u p v) (t.snd.natural u p v) }
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

variable (f : NatMap S P) (g : NatMap S Q)
    (w : ∀ j, ∀ {m} (t : (S.obj j).obj m), (a.val j).app ((f.val j).app t) =
      (b.val j).app ((g.val j).app t))

def pair : NatMap S (pullback a b) where
  val j := Fork.pair (f.val j) (g.val j) (w j)
  natural u t := Pair.ext (f.natural u t) (g.natural u t)

include w in
theorem meet (t : S.limit.obj n) : a.onLimit.app (f.onLimit.app t) =
    b.onLimit.app (g.onLimit.app t) :=
  Cone.ext fun p v => w p.first (t.val p v)

end NatMap

end Diagram
end WeakUnits.Bar
