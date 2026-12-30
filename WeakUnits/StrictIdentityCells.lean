module
public import WeakUnits.StrictSequentialComposition

@[expose] public section

/-! # The internal top identity of an iterated strict category -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {V : Cartesian} {n : Nat} {A : Enriched V} {a b c : A.Obj}
    {D : Description V n} {F : Family V} {x : (theta n).Obj}

def unitArrow (A : Enriched sets) (x : A.Obj) : Slot elements A :=
  ⟨x,x,(show Unit → A.hom x x from A.unit x) ()⟩

def topIdentity : (n : Nat) → ∀ T : (strict (n+1)).Obj, (cells (n+1) n).obj T →
    (cells (n+1) (n+1)).obj T
  | 0, T, p => unitArrow T p
  | n+1, _, p => ⟨p.src,p.dst,topIdentity n _ p.term⟩

theorem side_identity (n : Nat) (T : (strict (n+1)).Obj) (p : (cells (n+1) n).obj T) (e : Bool) :
    side (n+1) n e T (topIdentity n T p) = p := by
  induction n with
  | zero => cases e <;> rfl
  | succ n ih => exact congrArg (Slot.mk p.src p.dst) (ih _ p.term)

theorem first_left (T : (strict 1).Obj) (s : TopCells 1 T) :
    axis₀ 0 T (topIdentity 0 T (side 1 0 false T s)) s s := by
  change Enriched sets at T
  change Slot elements T at s
  obtain ⟨i,j,f⟩ := s
  let u : sets.Hom Unit (T.hom i j) := fun _ => f
  let v := (unitArrow T i).term
  have t : horizontal pairElements (A := T) (a := i) (b := i) (c := j) v f = f :=
    congrFun (T.left u) ()
  exact ⟨i,i,j,v,f,rfl,rfl,congrArg (Slot.mk i j) t.symm⟩

theorem first_right (T : (strict 1).Obj) (s : TopCells 1 T) :
    axis₀ 0 T s (topIdentity 0 T (side 1 0 true T s)) s := by
  change Enriched sets at T
  change Slot elements T at s
  obtain ⟨i,j,f⟩ := s
  let u : sets.Hom Unit (T.hom i j) := fun _ => f
  let v := (unitArrow T j).term
  have t : horizontal pairElements (A := T) (a := i) (b := j) (c := j) f v = f :=
    congrFun (T.right u) ()
  exact ⟨i,j,j,f,v,rfl,rfl,congrArg (Slot.mk i j) t.symm⟩

theorem second_left (T : (strict 2).Obj) (s : TopCells 2 T) :
    axis₁ 0 T (topIdentity 1 T (side 2 1 false T s)) s s :=
  ⟨s.src,s.dst,_,_,_,rfl,rfl,rfl,first_left _ s.term⟩

theorem second_right (T : (strict 2).Obj) (s : TopCells 2 T) :
    axis₁ 0 T s (topIdentity 1 T (side 2 1 true T s)) s :=
  ⟨s.src,s.dst,_,_,_,rfl,rfl,rfl,first_right _ s.term⟩

theorem third_left (T : (strict 3).Obj) (s : TopCells 3 T) :
    axis₂ 0 T (topIdentity 2 T (side 3 2 false T s)) s s :=
  ⟨s.src,s.dst,_,_,_,rfl,rfl,rfl,second_left _ s.term⟩

theorem third_right (T : (strict 3).Obj) (s : TopCells 3 T) :
    axis₂ 0 T s (topIdentity 2 T (side 3 2 true T s)) s :=
  ⟨s.src,s.dst,_,_,_,rfl,rfl,rfl,second_right _ s.term⟩

end
end WeakUnits.StrictTower.Globes
