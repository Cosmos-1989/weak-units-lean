module
public import WeakUnits.PureDiskSides
public import WeakUnits.BoundaryValues

@[expose] public section

/-! # The folded boundary of an identity cell on the pure site -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Fold
variable (r : Disks.Pair n)
variable {X : Pre (theta n)} {Y : Pre (siteCat n)} {m : Nat}

theorem boundary_label {K : SetPre (siteCat n)} (x : K.obj (small r)) :
    ∃ a : Site.Label (skin r) K, ∀ i, a.val _ (side r i) = x := by
  obtain ⟨l,h,_⟩ := (sides r).values K (fun _ => x) (fun _ _ => rfl)
  exact ⟨⟨fun f p => l.val f (((system n).proper_iff f).mp p),
    fun g f _ => l.natural f g _ _⟩,h⟩

def diagonal (Y : Pre (siteCat n)) : Map (Y.obj (small r)) (space (skin r) Y) where
  app {m} a := (boundary_label r (K := Y.level m) a).choose
  natural := by
    intro i j u a
    apply detect
    intro t
    exact ((boundary_label r (K := Y.level i) _).choose_spec t).trans
      (congrArg ((Y.obj (small r)).act u)
        ((boundary_label r (K := Y.level j) a).choose_spec t).symm)

theorem diagonal_value (a : (Y.obj (small r)).obj m) (i) :
    ((diagonal r Y).app a).val _ (side r i) = a :=
  (boundary_label r (K := Y.level m) a).choose_spec i

theorem diagonal_inj : Function.Injective (@(diagonal r Y).app m) := by
  intro a b h
  exact (diagonal_value r a true).symm.trans
    ((Site.Label.at_eq h _ (side r true)).trans (diagonal_value r b true))

def image (q : Presents X Y) : Map (X.obj r.low) (Y.obj (large r)) :=
  (X.act r.down).thenMap (q.compare.val (large r))

theorem image_side (q : Presents X Y) (a : (X.obj r.low).obj m) (i) :
    (Y.act (face r i)).app ((image r q).app a) = (q.compare.val (small r)).app a := by
  refine (q.compare.natural (face r i) ((X.act r.down).app a)).symm.trans ?_
  exact congrArg (q.compare.val (small r)).app
    ((X.comp (r.faces.face i) r.down a).trans
      ((congrArg (fun f => (X.act f).app a) (r.split i)).trans (X.ident a)))

theorem commutes (q : Presents X Y) :
    (image r q).thenMap (evaluate Y (skin r)) =
      (q.compare.val (small r)).thenMap (diagonal r Y) :=
  Map.ext fun a => detect r fun i => (image_side r q a i).trans (diagonal_value r _ i).symm

end Fold

end
end WeakUnits.Theta.Positive.PureSite
