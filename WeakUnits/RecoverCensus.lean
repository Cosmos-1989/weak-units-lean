module
public import WeakUnits.ClassifiedSuspension

@[expose] public section

/-! # Reflecting the classification of named globes from a pure replacement -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section

open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {s : Prop} {n m : Nat}

theorem Lists.pull {f : Map K L} (h : HEquiv f) {v : I → K.obj 0} {u : I → L.obj 0}
    (e : ∀ i, f.app (v i) = u i) (c : Lists s u) : Lists s v where
  onto t := by
    obtain ⟨i,x⟩ := c.onto (f.app t)
    exact ⟨i,h.one ((congrArg L.cls (e i)).trans x)⟩
  one j a b x := c.one j _ _ (by
    rw [← e,← e]
    exact congrArg f.components x)

theorem Census.pull {p : Map K L} {z : L.obj 0} {v : I → K.obj 0}
    {q : Map P Q} {t : Q.obj 0} {u : I → P.obj 0}
    {f : Map (fibre p z).toSimp (fibre q t).toSimp} (h : HEquiv f)
    (l : I → (fibre p z).toSimp.obj 0) (e : ∀ i, (l i).val = v i)
    (d : ∀ i, (f.app (l i)).val = u i) (c : Census s q t u) : Census s p z v :=
  of_lists (l := l) (Lists.pull h (fun i => Subtype.ext (d i)) c.lists) e

variable {X : Pre (theta n)} {Z : Pre (siteCat n)} (r : Disks.Pair n)
    {e : Bool → (X.obj r.low).obj 0} {v : I → (X.obj r.high).obj 0}

open Strings Collapse Rect
open Fold (small large sides)
variable (u : Presents X Z)

theorem reflect_pure (k : InjectiveFibrant X) (p : Parallel X (z := r.low) e)
    (l : ∀ i, (pair r.faces X).app (v i) = (e false,e true))
    (c : onPair s (sides r) Z (fun i => (u.compare.val (small r)).app (e i))
      (fun j => (u.compare.val (large r)).app (v j))) :
    onPair s r.faces X e v := by
  obtain ⟨b,a⟩ := boundary r.faces p.agrees
  have h (i) : ((changeRim r u).app b).val _ (side (sides r) i) =
      (u.compare.val (small r)).app (e i) :=
    (changeRim_side r u b i).trans (congrArg (u.compare.val (small r)).app (a i))
  let g (i) : (fibre (pair r.faces X) (e false,e true)).toSimp.obj 0 :=
    ⟨v i,(l i).trans ((times _ _).constant_zero _).symm⟩
  apply (onPair_iff r.faces a).mpr
  exact Census.pull
    (Pasting.Over.equiv (f := u.compare.val (large r)) (g := changeRim r u) _ _
      (Augmented.Wall.square (closed n) (Disks.point n) (pure_globe n) (high r) r.isHigh u.compare)
      rfl (evaluate_fib k _) (evaluate_fib u.fibrant _) (space_kan k _) (space_kan u.fibrant _)
      (u.equivalence (high r)) (Augmented.Wall.equiv (closed n) (Disks.point n) (pure_globe n)
        (high r) r.isHigh u.compare k u.fibrant u.equivalence))
    (fun i => (compare r.faces a).to.app (g i)) (fun _ => rfl) (fun _ => rfl)
    ((onPair_iff (sides r) h).mp c)

end Classified

end
end WeakUnits.Theta.Indexed
