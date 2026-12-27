module
public import WeakUnits.CommonFaceValue

@[expose] public section

/-! # Inner horn filling for the diagonal of a complete Segal space -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v
variable {m n k l r : Nat}

namespace Embedding
variable {K L : Space.{u} 0} {A B : Space.{v} 1}

namespace JointHorn
open MG.Inner (horn)
open MG.Pin (Miss)
variable {i j t : Fin (n+1)}

theorem duplicate (z : (firstHorn i).pt () k) : Common i z.val z.val := by
  obtain ⟨j,h,v⟩ := z.property
  have t : Miss z.val j.val := fun x e => v x (Fin.ext e)
  exact ⟨j,h,t,t⟩

def onBoth (z : (firstHorn i).pt () k) : (shared i).obj.pt (k,()) k :=
  ⟨(⟨z.val,by obtain ⟨j,h,u,_⟩ := duplicate z; exact ⟨j,h,u⟩⟩,ULift.up z.val),duplicate z⟩

theorem diagonal_value (f : Hom (firstHorn i) (diagonal A)) (z : (firstHorn i).pt () k) :
    (paint f).app (onBoth z) = f.app z := by
  obtain ⟨j,h,u,_⟩ := duplicate z
  refine (value_eq f (duplicate z) h u u).trans ?_
  exact (raw_on f h u (Delta.ident k) (Delta.ident k)).trans (A.ident (f.app z))

abbrev square (n : Nat) := prod (CSS.row n) (vert 1 (axis n))

def across (f : Hom (square n) A) : Hom (Horns.simplex n) (diagonal A) where
  app {_ k} a := f.app (p := (k,())) (k := k) (a,ULift.up a)
  nat _ d x := f.nat (horizontalOp d) d (x,ULift.up x)

theorem fill {X : Space.{1} 1} (d : CSS.Complete X) (l : 0 < i.val) (r : i.val < n) :
    Extends (Horns.horn i) (diagonal X) := by
  intro f
  obtain ⟨w,e⟩ := open_strip d.fibrant i (paint f)
  obtain ⟨g,t⟩ := MG.Inner.family (T := axis n) (MG.Inner.horn_exact d l r) w
  refine ⟨across g,Hom.ext ?_⟩
  intro p k z
  exact (app_eq t (onBoth z).val).trans ((app_eq e (onBoth z)).trans (diagonal_value f z))

end JointHorn
end Embedding
end
end WeakUnits.Rezk.Kan
