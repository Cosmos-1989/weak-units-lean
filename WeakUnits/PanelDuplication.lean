module
public import WeakUnits.PanelRefinement

@[expose] public section

/-! # Duplicating a pure column and locating the new seam -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

open Insertion
variable {i : Fin X.outer.len}

def double (X : Profile 2) (i : Fin X.outer.len) : Profile 2 where
  shape := twice X.outer i
  pure := by
    refine ⟨2,?_⟩
    rintro e (⟨h,_⟩|⟨k,d,t,rfl⟩)
    · cases h
    let s := X.slot (copyOf i k)
    obtain ⟨w,g⟩ := s.pure
    have q := g _ ((PureSite.Binary.tall 1 _).mp s.tall)
    exact congrArg Nat.succ ((g _ t).trans q.symm)
  tall := ⟨⟨0,Nat.zero_lt_succ _⟩,(X.slot (copyOf i ⟨0,Nat.zero_lt_succ _⟩)).tall⟩

theorem double_large (X : Profile 2) (i : Fin X.outer.len) : (double X i).large :=
  fun e => Nat.not_le_of_gt (Nat.succ_lt_succ X.positive) e.1

abbrev collapse (t : Label G (double X i)) : Label G X := merge (by decide) i t

def expansion (t : Label G (double X i)) : Ref (collapse t) t :=
  ⟨diagonal (X := X.outer) i,positive i,Insertion.active i,rfl⟩

variable (D : Widths U)

theorem duplication_width (t : Label G (double X i)) :
    Band.width D (X.slot i).positive (before t) =
      Band.width D ((double X i).slot (front i)).positive (row t (front i)) := by
  have e (j : Fin X.outer.len) (k : Fin (X.outer.len+1)) (w : Theta.Cross (skipAt i) j k) :
      Band.width D (X.slot j).positive (part t j k w) =
        Band.width D ((double X i).slot k).positive (row t k) := by
    obtain rfl := (of_copy w).symm
    exact congrArg (Band.width D (X.slot (copyOf i k)).positive) (same_part t k)
  exact e i (front i) (front_in i)

theorem half_coord (t : Label G (double X i)) :
    coord D t (i.val+1) (Nat.le_succ_of_le i.isLt) =
      coord D (collapse t) i.val (Nat.le_of_lt i.isLt) +
        Band.width D (X.slot i).positive (before t) := by
  have a := (expansion t).position D i.val (Nat.le_of_lt i.isLt)
  have b : (expansion t).outer.atV i.val (Nat.le_of_lt i.isLt) = i.val :=
    ite_eq_left (Nat.le_refl _)
  have k := a.trans (coord_eq D t (b := Nat.le_of_lt (front i).isLt) b)
  exact (row_dist D t (front i)).trans
    (Native.String.pairEq Nat.add k.symm (duplication_width D t).symm)

theorem unique_duplicate {t u : Label G (double X i)}
    (p : collapse t = collapse u)
    (q : coord D t (i.val+1) (Nat.le_succ_of_le i.isLt) =
      coord D u (i.val+1) (Nat.le_succ_of_le i.isLt)) : t = u := by
  rw [half_coord,half_coord,p] at q
  have v : H (before t) (after t) (row (collapse t) i) := join_parts (by decide) t
  rw [p] at v
  obtain ⟨a,b⟩ := Band.rigid D (X.slot i).positive v (join_parts (by decide) u)
    (Nat.add_left_cancel q)
  exact same_split p a b

end Panel

end
end WeakUnits.Cells.Plane
