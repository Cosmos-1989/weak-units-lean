module
public import WeakUnits.GlobularDirections
public import WeakUnits.StrictTripleAction

@[expose] public section

/-! # Horizontal composition is associative and compatible with functors and products -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {F : Family V} {n k i j : Nat}

variable {D : Description V n} {x : (theta n).Obj}
    (R : Reading D x F) (p : Pairing F) {A B : Enriched V}
    {a b c : A.Obj} {u v w : B.Obj}
include R

theorem horizontal_pair (s : F.obj (A.hom a b)) (t : F.obj (A.hom b c))
    (l : F.obj (B.hom u v)) (r : F.obj (B.hom v w)) :
    p.pair (horizontal p s t) (horizontal p l r) =
      horizontal p (A := product A B) (a := (a,u)) (b := (b,v)) (c := (c,w))
        (p.pair s l) (p.pair t r) := by
  apply Eq.trans (R.read_name _).symm
  refine Eq.trans ?_ (R.read_name _)
  apply congrArg R.read
  rw [name_pair R p, name_mul R p, name_mul R p, name_mul R p, name_pair R p, name_pair R p]
  apply V.detect
  · rw [V.first]
    refine Eq.trans ?_ ((proj₁ A B).comp (x := (a,u)) (y := (b,v)) (z := (c,w)) _ _).symm
    change A.mul _ _ = A.mul (V.mul _ (V.fst _ _)) (V.mul _ (V.fst _ _))
    erw [V.first,V.first]
    rfl
  rw [V.second]
  refine Eq.trans ?_ ((proj₂ A B).comp (x := (a,u)) (y := (b,v)) (z := (c,w)) _ _).symm
  change B.mul _ _ = B.mul (V.mul _ (V.snd _ _)) (V.mul _ (V.snd _ _))
  erw [V.second,V.second]
  rfl

theorem across_coherent : Coherent p.inside (Across p) where
  unique := by
    rintro A _ _ _ _ ⟨i,j,l,s,t,rfl,rfl,rfl⟩ ⟨u,v,w,f,g,h,k,rfl⟩
    obtain ⟨rfl,rfl,e⟩ := Slot.mk.inj h
    obtain ⟨_,rfl,d⟩ := Slot.mk.inj k
    cases eq_of_heq e
    cases eq_of_heq d
    rfl
  assoc := by
    rintro A _ _ _ _ _ ⟨i,j,l,s,t,rfl,rfl,rfl⟩ ⟨u,v,w,f,g,h,rfl,rfl⟩
    obtain ⟨rfl,rfl,e⟩ := Slot.mk.inj h
    cases eq_of_heq e
    exact ⟨_,⟨i,l,w,_,g,rfl,rfl,rfl⟩,i,j,w,s,_,rfl,rfl,
      congrArg (Slot.mk i w) (horizontal_assoc R p s t g)⟩
  natural := by
    rintro A B _ _ _ G ⟨i,j,k,s,t,rfl,rfl,rfl⟩
    change Functor A B at G
    exact ⟨G.obj i,G.obj j,G.obj k,_,_,rfl,rfl,congrArg (Slot.mk _ _) (horizontal_map G R p s t)⟩
  joint := by
    rintro A B _ _ _ _ _ _ ⟨i,j,k,s,t,rfl,rfl,rfl⟩ ⟨u,v,w,l,r,rfl,rfl,rfl⟩
    exact ⟨(i,u),(j,v),(k,w),_,_,rfl,rfl,congrArg (Slot.mk _ _) (horizontal_pair R p s t l r)⟩

end
end WeakUnits.StrictTower.Globes
