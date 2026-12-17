module
public import WeakUnits.SimplicialSkeleton

@[expose] public section

/-! # Disjoint attachment of all nondegenerate simplices of a fixed degree -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Skeleta
open Theta.Collapse.Wreath

theorem iso {u : Arrow n n} {a : X.obj n} (h : ¬ (sk X n).has (X.act u a)) :
    u = Arrow.ident n := by
  have t : Onto u := Classical.byContradiction (fun k => h (drop k a))
  exact split_id t.choose_spec

theorem unique {u v : Arrow m n} {a b : X.obj n}
    (h : ¬ (sk X n).has (X.act u a)) (e : X.act u a = X.act v b) :
    a = b ∧ u = v := by
  obtain ⟨s,j⟩ := show Onto u from Classical.byContradiction fun k => h (drop k a)
  have r (p : Arrow n m) (g : Sec p u) :
      X.act (p.comp v) b = a :=
    (X.comp p v b).symm.trans ((congrArg (X.act p) e.symm).trans
      ((X.comp p u a).trans ((congrArg (fun w => X.act w a) g).trans (X.ident _))))
  have t (p : Arrow n m) (g : Sec p u) : p.comp v = Arrow.ident n :=
    iso (a := b) (fun d => h ((sk X n).stable u (by rw [← r p g]; exact d)))
  refine ⟨(r s j).symm.trans ((congrArg (fun w => X.act w b) (t s j)).trans (X.ident _)),
    Arrow.ext ?_⟩
  intro i hi
  obtain ⟨p,g,k⟩ := vertex j i hi
  have aux (l hl) (eq : l = i) : v.atV l hl = v.atV i hi := by subst l; rfl
  exact (congrArg (fun f : Arrow n n => f.atV _ (u.bound i hi)) (t p g)).symm.trans (aux _ _ k)

theorem old_iff {a : X.obj n} (h : ¬ (sk X n).has a) (u : Arrow m n) :
    (sk X n).has (X.act u a) ↔ (boundary n).has u := by
  refine ⟨?_,fun g => drop g a⟩
  rintro w ⟨s,e⟩
  have b := (sk X n).stable s w
  rw [X.comp,show s.comp u = Arrow.ident n from e,X.ident] at b
  exact h b

theorem generate {t : X.obj m} (h : (sk X (n+1)).has t) (d : ¬ (sk X n).has t) :
    ∃ (a : X.obj n) (u : Arrow m n), ¬ (sk X n).has a ∧ Onto u ∧ X.act u a = t := by
  obtain ⟨k,r,u,a,rfl⟩ := h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with rfl|v
  · exact ⟨a,u,fun b => d ((sk _ _).stable u b),Classical.byContradiction (fun z => d (drop z a)),rfl⟩
  exact (d ⟨k,v,u,a,rfl⟩).elim

def attach (X : Simp) (n) : Attachment (sk X n) (sk X (n+1)) (boundary n) (full _)
    {a : X.obj n // ¬ (sk X n).has a} where
  maps a := ⟨fun u => X.act u a.val,fun u v => (X.comp u v _).symm⟩
  old := le
  land a u _ := (sk X _).stable u (all a.val)
  boundary a u _ := old_iff a.property u
  cover := by
    intro m t h d
    obtain ⟨a,u,z,_,r⟩ := generate h d
    exact ⟨⟨a,z⟩,u,trivial,r⟩
  separate := by
    intro m a b u v _ _ h _ e
    obtain ⟨r,k⟩ := unique (fun q => h ((old_iff a.property u).mp q)) e
    exact ⟨Subtype.ext r,k⟩

end Skeleta
end WeakUnits.Pasting
