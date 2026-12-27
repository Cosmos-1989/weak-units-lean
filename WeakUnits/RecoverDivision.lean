module
public import WeakUnits.CutsOfDivision

@[expose] public section

/-! # Recovering a labelled division from an enumeration of its cuts -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
open Band
namespace Panel
open Stage Interval
variable {G K : U.Ends → Type} {x y z : Tile G} {n k i j l m r : Nat}

namespace CutChain
variable {a b c : CutChain x n}

theorem includes_self (a : CutChain x n) : Includes a a :=
  ⟨fun h => h,fun _ _ _ => rfl⟩

theorem Listing.same (s t : Listing a) : s.division = t.division :=
  Division.antisymm (s.refines t (includes_self a)) (t.refines s (includes_self a))

theorem recognize (d : Division x) (f : Arrow d.shape.outer.len n) (h : Increasing f)
    (e : ∀ i, Runs.Occurs f i ↔ a.mark i)
    (w : ∀ i : Fin d.shape.outer.len,
      a.part (f.atV i.val (Nat.le_of_lt i.isLt)) (f.atV (i.val+1) i.isLt) =
        cell (boxes d.labels i)) : a.realize = d := by
  let s : Listing a := ⟨_,f,h,e⟩
  refine (a.list.same s).trans (Eq.symm (Division.by_size (a := d) (b := s.division) ?_ (Nat.le_refl _)))
  apply Refines.from_blocks (P := d.shape) (Q := s.shape) (s := d.labels) (t := s.strip)
    (Arrow.ident _) (Increasing.ident _) ⟨rfl,rfl⟩
  intro i
  exact Stage.cell.inj ((w i).symm.trans (s.reads (Nat.lt_succ_self i.val) i.isLt))

end CutChain

namespace Division
variable (d : Division x)

def coordinates : Arrow d.shape.outer.len (area x) where
  atV := d.idx
  bound i h := d.index_bound (d.hit i h)
  mono i j hi hj p := by
    rcases Nat.eq_or_lt_of_le p with rfl|u
    · exact Nat.le_refl _
    exact Nat.le_of_lt (level_strict d.labels u)

theorem increasing : Increasing d.coordinates := fun _ _ _ _ h => level_strict d.labels h

theorem restore : d.cuts.realize = d := by
  apply CutChain.recognize d d.coordinates d.increasing (fun _ => Iff.rfl)
  intro i
  exact (d.reads (Nat.lt_succ_self i.val) i.isLt).trans (congrArg cell (portion_one _ i.isLt))

end Division

end Panel

end
end WeakUnits.Cells.Plane
