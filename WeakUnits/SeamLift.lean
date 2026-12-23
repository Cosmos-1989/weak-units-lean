module
public import WeakUnits.LocateSeam

@[expose] public section

/-! # The universal refinement of a panel that exposes a specified seam -/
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

variable {t : Label G (double X i)} {u : Label G Y} (D : Widths U)

def position (D : Widths U) (t : Label G (double X i)) :=
  coord D t (i.val+1) (Nat.le_succ_of_le i.isLt)

theorem reflect (s : Label G X) {a : l ≤ X.outer.len} {b : m ≤ X.outer.len}
    (e : coord D s l a < coord D s m b) : l < m := by
  apply Nat.lt_of_not_ge
  intro g
  rcases Nat.eq_or_lt_of_le g with rfl|p
  · exact Nat.lt_irrefl _ e
  exact (Nat.not_lt_of_ge (Nat.le_of_lt (inc D s p))) e

theorem between (f : Ref (collapse t) u) {w : l ≤ Y.outer.len}
    (p : coord D u l w = position D t) : Insertion.Between f.outer i l := by
  have r := f.position D i.val (Nat.le_of_lt i.isLt)
  have s := f.position D (i.val+1) i.isLt
  have a := (expansion t).position D i.val (Nat.le_of_lt i.isLt)
  have b := (expansion t).position D (i.val+1) i.isLt
  let q : i.val+1 ≤ (double X i).outer.len := Nat.le_succ_of_le i.isLt
  have v : (expansion t).outer.atV i.val (Nat.le_of_lt i.isLt) < i.val+1 := by
    change (skipAt i).atV _ _ < _
    rw [skip_value,ite_eq_left (Nat.le_refl _)]
    exact Nat.lt_succ_self _
  have g : i.val+1 < (expansion t).outer.atV (i.val+1) i.isLt := by
    change _ < (skipAt i).atV _ _
    rw [skip_value,ite_eq_right (Nat.not_succ_le_self _)]
    exact Nat.lt_succ_self _
  have strict₁ := inc D t (a := (expansion t).outer.bound _ (Nat.le_of_lt i.isLt)) (b := q) v
  have strict₂ := inc D t (a := q) (b := (expansion t).outer.bound _ i.isLt) g
  exact ⟨reflect D u (Nat.lt_of_le_of_lt (Nat.le_of_eq (r.symm.trans a)) (Nat.lt_of_lt_of_eq strict₁ p.symm)),
    reflect D u (Nat.lt_of_le_of_lt (Nat.le_of_eq p) (Nat.lt_of_lt_of_eq strict₂ (b.symm.trans s)))⟩

theorem lift (f : Ref (collapse t) u) (p : Sees D (position D t) u) :
    ∃ g : Ref t u, (expansion t).seq g = f := by
  obtain ⟨l,w,q⟩ := p
  have c := between D f q
  let b := Insertion.lift (f := f.map) f.pos.1 c
  have bp : (site 2).has b := lift_pos f.pos c
  have ba : (Support.thetaSystem 2).active b := lift_active f.pos.1 c f.act
  let v : Label G (double X i) := restrict (X := double X i) (Y := Y) b bp u
  let j : Ref v u := ⟨b,bp,ba,rfl⟩
  have e : collapse v = collapse t := by
    have z : ((expansion v).seq j).map = f.map := lift_eq (f := f.map) f.pos.1 c
    have aux {x y : Label G X} (a : Ref x u) (b : Ref y u) (e : a.map = b.map) : x = y := by
      rcases a with ⟨f,p,t,rfl⟩
      rcases b with ⟨g,s,l,rfl⟩
      cases e
      rfl
    exact aux _ f z
  have k : v = t := unique_duplicate D e ((j.position D _ (Nat.le_succ_of_le i.isLt)).trans
    ((coord_eq D u (b := w) (inserted f.pos.1 c)).trans q))
  exact ⟨⟨b,bp,ba,k⟩,Ref.ext (lift_eq (f := f.map) f.pos.1 c)⟩

include D in
theorem lift_unique {f g : Ref t u} (p : (expansion t).seq f = (expansion t).seq g) : f = g :=
  Ref.ext (determined (i := i) (f.unique_outer D g) (congrArg Ref.map p))

end Panel

end
end WeakUnits.Cells.Plane
