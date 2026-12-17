module
public import WeakUnits.SimplicialHomotopy
public import WeakUnits.ThetaCollapseSplit

@[expose] public section

/-! # Small-dimensional simplices, omitted vertices and split ordinal maps -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Skeleta
open Theta.Collapse.Wreath

def sk (X : Simp) (n : Nat) : Sub X where
  has t := ∃ k, k < n ∧ ∃ (u : Arrow _ k) (v : X.obj k), X.act u v = t
  stable := by
    rintro _ _ a _ ⟨k,h,u,v,rfl⟩
    exact ⟨k,h,a.comp u,v,(X.comp a u v).symm⟩

theorem le : Below (sk X n) (sk X (n+1)) := by
  rintro _ _ ⟨k,h,g⟩
  exact ⟨k,Nat.lt_succ_of_lt h,g⟩

theorem all (t : X.obj n) : (sk X (n+1)).has t :=
  ⟨n,Nat.lt_succ_self _,_,_,X.ident t⟩

def Onto (p : Arrow m n) := ∃ s : Arrow n m, Sec s p

def boundary (n : Nat) : Sub (simplex n) where
  has t := ¬ Onto t
  stable u _ h := fun ⟨s,e⟩ => h ⟨s.comp u,e⟩

theorem misses {p : Arrow m n} (h : ¬ Onto p) :
    ∃ j, j ≤ n ∧ ∀ i hi, p.atV i hi ≠ j := by
  apply Classical.byContradiction
  intro no
  have hits (j) (g : j ≤ n) : ∃ i, ∃ hi : i ≤ m, p.atV i hi = j := by
    exact Classical.byContradiction fun e => no ⟨_,g,fun i hi v => e ⟨i,hi,v⟩⟩
  let a := fun j g => (hits j g).choose
  have b (j g) : a j g ≤ m := (hits j g).choose_spec.choose
  have r (j g) : p.atV _ (b j g) = j := (hits j g).choose_spec.choose_spec
  apply h
  refine ⟨⟨a,b,?_⟩,Arrow.ext r⟩
  intro i j hi hj e
  rcases Nat.eq_or_lt_of_le e with rfl|u
  · exact Nat.le_refl _
  apply Nat.le_of_not_gt
  intro w
  have l := p.mono _ _ (b j hj) (b i hi) (Nat.le_of_lt w)
  rw [r j hj,r i hi] at l
  omega

theorem smaller {p : Arrow m n} (h : ¬ Onto p) :
    ∃ k, k < n ∧ ∃ (u : Arrow m k) (v : Arrow k n), u.comp v = p := by
  obtain ⟨j,hj,miss⟩ := misses h
  have pos : 0 < n := by
    have := p.bound 0 (Nat.zero_le _)
    have := miss 0 (Nat.zero_le _)
    omega
  let u : Arrow m (n-1) :=
    { atV i hi := if p.atV i hi < j then p.atV i hi else p.atV i hi - 1
      bound i hi := by have := p.bound i hi; split <;> omega
      mono i l hi hl e := by have := p.mono i l hi hl e; split <;> split <;> omega }
  let v : Arrow (n-1) n :=
    { atV i _ := if i < j then i else i+1
      bound i hi := by split <;> omega
      mono i l hi hl e := by split <;> split <;> omega }
  refine ⟨_,by omega,u,v,Arrow.ext ?_⟩
  intro i hi
  have := miss i hi
  simp only [Arrow.comp,u,v]
  split <;> (try split) <;> omega

theorem drop {u : Arrow m n} (h : ¬ Onto u) (a : X.obj n) : (sk X n).has (X.act u a) := by
  obtain ⟨k,t,f,g,rfl⟩ := smaller h
  exact ⟨k,t,_,_,X.comp f g a⟩

end Skeleta
end WeakUnits.Pasting
