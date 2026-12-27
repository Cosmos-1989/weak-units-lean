module
public import WeakUnits.LowerRetyping

@[expose] public section

/-! # Extracting a genuine proper factor from a shorter globe restriction -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Native.String Family.Mark
namespace Footprint
variable {G : U.Ends → Type} {x y z : Tile G} {p q : Alphabet.Word (two G)}

theorem direct (P : Profile 2) (s : ((two G).atShape P.shape).X PUnit.unit)
    (f : (theta 2).hom (topGlobe 2).obj P.shape) (v : (site 2).has f)
    (r : ((two G).pull f v).val PUnit.unit s = disk x)
    (t : Native.total (two G) P s = disk z) (a : area x < area z) :
    Term.Direct (pureNerve (two G)) (disk x) (disk z) := by
  let b : (siteCat 2).Obj := some ⟨P.shape,P.pure⟩
  have k : ¬ PureSite.low 2 b := (tall_iff 2 _).mp P.tall
  let u : (siteCat 2).hom (peak 2) b := ⟨f,v⟩
  let B := pureNerve (two G)
  have h : Term.total (peak_high 2) (B.res u s) = disk x := (Term.total_peak _).trans r
  have j : Term.total (P := B) k s = disk z := t
  have d : ¬ (system 2).active u := by
    intro e
    have w : x = z := congrArg (readDisk (G := G))
      (h.symm.trans ((Term.total_res (P := B) u e (peak_high 2) k s).trans j))
    exact Nat.ne_of_lt a (congrArg area w)
  rw [← h,← j]
  exact .part _ _ _ _ d

theorem less {i} (p : Product (free U.next G) i x y z) : area x < area z ∧ area y < area z := by
  have r : area z = area x + area y := p.count (Arity.freeArity _ _)
  have := area_pos x
  have := area_pos y
  omega

def Children (x y z : Tile G) :=
  Term.Direct (pureNerve (two G)) (disk x) (disk z) ∧
  Term.Direct (pureNerve (two G)) (disk y) (disk z)

end Footprint

end
end WeakUnits.Cells.Plane
