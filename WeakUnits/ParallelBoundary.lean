module
public import WeakUnits.FoldedBoundary
public import WeakUnits.HitsByParallelCells

@[expose] public section

/-! # Reading a globe boundary as a pair over any exact test for parallelism -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Fold
variable (r : Disks.Pair n)
variable {X : Pre (theta n)} {Y : Pre (siteCat n)} {m : Nat}

open Pasting (Over KanFibration)
variable {B : Simp} (p : Map (Y.obj (small r)) B)

def SameBoundary : Prop :=
  ∀ {m} {x y : (Y.obj (small r)).obj m}, p.app x = p.app y ↔
    (evaluate Y ((system n).proper (small r))).app x =
    (evaluate Y ((system n).proper (small r))).app y

variable (h : SameBoundary r p)

include h in
theorem parallel (a : (space (skin r) Y).obj m) :
    p.app (a.val _ (side r false)) = p.app (a.val _ (side r true)) := by
  apply h.mpr
  apply Site.Label.ext
  intro x f k
  have e := ((sides r).meet f f).mpr ⟨rfl,((system n).proper_iff _).mp k⟩
  exact (a.natural f _ (side r false)).symm.trans
    ((a.congr _ _ e).trans (a.natural f _ (side r true)))

def read (h : SameBoundary r p) : Map (space (skin r) Y) (Pasting.Fork.obj p p) where
  app a := ⟨_,_,parallel r p h a⟩
  natural _ _ := rfl

theorem read_one (h : SameBoundary r p) (m : Nat) : Function.Injective (@(read r p h).app m) := by
  intro x y t
  apply detect
  intro i
  cases i
  · exact congrArg Pasting.Fork.Pair.fst t
  exact congrArg Pasting.Fork.Pair.snd t

theorem read_onto (h : SameBoundary r p) (v : (Pasting.Fork.obj p p).obj m) :
    ∃ a, (read r p h).app a = v := by
  let z (i : Bool) := if i then v.snd else v.fst
  have s : ∀ {x} (f : (siteCat n).hom x (small r)), ¬ (system n).active f →
      (Y.level m).res f (z false) = (Y.level m).res f (z true) :=
    fun f k => Site.Label.at_eq (h.mp v.meet) f (((system n).proper_iff f).mpr k)
  obtain ⟨l,t,_⟩ := (sides r).values (Y.level m) z s
  exact ⟨⟨fun f k => l.val f (((system n).proper_iff f).mp k),
    fun g f _ => l.natural f g _ _⟩,Pasting.Fork.Pair.ext (t false) (t true)⟩

theorem read_trivial (h : SameBoundary r p) : TrivialFibration (read r p h) :=
  TrivialFibration.of_bijective (read_one r p h) (fun _ => read_onto r p h)

theorem paired_kan (h : SameBoundary r p) (k : InjectiveFibrant Y) :
    KanFibration ((evaluate Y (skin r)).thenMap (read r p h)) :=
  Bar.Diagram.NatMap.kan_seq (evaluate_fib k _) (TrivialFibration.kan (read_trivial r p h))

end Fold

end
end WeakUnits.Theta.Positive.PureSite
