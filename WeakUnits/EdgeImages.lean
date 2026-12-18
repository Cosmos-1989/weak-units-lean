module
public import WeakUnits.VertexImages

@[expose] public section

/-! # Containment of a suspended cell in an active image -/
namespace WeakUnits.Theta
open Site
namespace Expansion
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

open Collapse.Wreath Strings
open Pasting (Arrow)
open Support (wreathSystem)
variable {X Y Z : Shape C} {m n : Nat}


theorem post_edge (f : Hom X Y) (a : (wreathSystem S).inert f)
    {k : Fin X.len} {j : Fin Y.len} (h : Cross f.outer k j) (r : C.hom g (X.slot k)) :
    mul (edge k r) f = edge j (C.mul r (f.inner _ _ h)) := by
  refine Hom.ext (Arrow.ext ?_) ?_
  · intro i hi
    change f.outer.atV _ ((edge k r).outer.bound i hi) = j.val + i
    rw [a.1,Support.Ordinal.pos a.1 h,Nat.add_assoc]
    rfl
  intro i l p q
  obtain rfl := edge_unique j q
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact component _ _ _ _ _ (hit_edge k r) h _

theorem edge_exists (f : Hom X Y) (a : (wreathSystem S).inert f)
    (j : Fin Y.len) (w : C.hom g (Y.slot j)) (k : S.inert w) :
    (∃ r, mul r f = edge j w) ↔ ∃ i, ∃ h : Cross f.outer i j, ∃ r, C.mul r (f.inner i j h) = w := by
  constructor
  · rintro ⟨u,e⟩
    have m : (wreathSystem S).inert u :=
      (wreathSystem S).inert_cancel a (by change (wreathSystem S).inert (mul u f); rw [e]; exact edge_inert k)
    obtain ⟨i,b,t,rfl⟩ := inert_single S m
    have l : Cross (mul (edge i b) f).outer (0 : Fin 1) j := e.symm ▸ hit_edge j w
    obtain ⟨q,v,h⟩ := split_cross l
    obtain rfl := edge_unique i v
    exact ⟨i,h,b,(component _ _ _ i j v h l).symm.trans
      (Support.Wreath.inner_eq e _ _ l (hit_edge j w))⟩
  rintro ⟨i,h,b,rfl⟩
  exact ⟨_,post_edge f a h b⟩

theorem in_edge (f : Hom X Y) (j : Fin Y.len) (w : C.hom g (Y.slot j)) (k : S.inert w) :
    Inside (wreathSystem S) f (edge j w) ↔
      ∃ i, ∃ h : Cross f.outer i j, Inside S (f.inner i j h) w := by
  obtain ⟨Z,a,b,h,t,rfl⟩ := (wreathSystem S).factor f
  refine (image_iff h t _).trans ((edge_exists b t _ _ k).trans ?_)
  constructor
  · rintro ⟨l,v,u⟩
    obtain ⟨i,p⟩ := Support.Ordinal.onto h.1 l
    refine ⟨i,compose_cross p v,?_⟩
    erw [component a b i l j p v]
    exact (image_iff (h.2 i l p) (t.2 l j v) w).mpr u
  rintro ⟨i,p,u⟩
  obtain ⟨l,e,v⟩ := split_cross p
  erw [component a b i l j e v] at u
  exact ⟨l,v,(image_iff (h.2 i l e) (t.2 l j v) w).mp u⟩
end Expansion
end WeakUnits.Theta
