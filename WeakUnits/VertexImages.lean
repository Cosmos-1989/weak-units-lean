module
public import WeakUnits.IntervalImages

@[expose] public section

/-! # The vertices of the support are precisely the closed outer interval -/
namespace WeakUnits.Theta
open Site
namespace Expansion
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

open Collapse.Wreath Strings
open Pasting (Arrow)
open Support (wreathSystem)
variable {X Y Z : Shape C} {m n : Nat}


theorem extremes {a : Arrow m n} {b : Arrow n k} (h : Support.Ordinal.Active a)
    (t : Support.Ordinal.Inert b) : (a.comp b).first = b.first ∧
      (a.comp b).last = b.first + n := by
  change b.atV _ (a.bound 0 _) = _ ∧ b.atV _ (a.bound m _) = _
  rw [t,t]
  exact ⟨by change b.first + a.first = _; rw [h.1,Nat.add_zero],
    congrArg _ h.2⟩

theorem in_vertex (S : Support C) (f : Hom X Y) (i hi) :
    Inside (wreathSystem S) f (vertex Y i hi) ↔ f.outer.first ≤ i ∧ i ≤ f.outer.last := by
  obtain ⟨Z,a,b,h,t,rfl⟩ := (wreathSystem S).factor f
  have e := extremes h.1 t.1
  erw [image_iff h t (vertex Y i hi)]
  change _ ↔ (a.outer.comp b.outer).first ≤ i ∧ i ≤ (a.outer.comp b.outer).last
  rw [e.1,e.2]
  constructor
  · rintro ⟨p,g⟩
    have v : b.outer.atV _ (p.outer.bound 0 _) = i := congrArg (fun s => s.outer.first) g
    rw [t.1] at v
    have w := p.outer.bound 0 (Nat.zero_le _)
    omega
  rintro ⟨l,r⟩
  have k : i - b.outer.first ≤ Z.len := by omega
  refine ⟨vertex Z _ k,point_one ?_⟩
  change b.outer.atV _ k = i
  rw [t.1]
  omega

theorem in_point (S : Support C) (f : Hom X Y) (i hi k hk) :
    Inside (wreathSystem S) (mul (vertex X k hk) f) (vertex Y i hi) ↔
      f.outer.atV k hk = i := by
  rw [in_vertex]
  exact ⟨fun h => Nat.le_antisymm h.1 h.2,fun e => ⟨Nat.le_of_eq e,Nat.le_of_eq e.symm⟩⟩

def Span (f : Arrow m n) (j : Fin m) (i : Nat) :=
  f.atV j.val (Nat.le_of_lt j.isLt) ≤ i ∧ i ≤ f.atV (j.val+1) j.isLt

theorem in_slot (S : Support C) (f : Hom X Y) (i hi) (k : Fin X.len) (r : C.hom x (X.slot k)) :
    Inside (wreathSystem S) (mul (edge k r) f) (vertex Y i hi) ↔ Span f.outer k i :=
  in_vertex S _ _ _
end Expansion
end WeakUnits.Theta
