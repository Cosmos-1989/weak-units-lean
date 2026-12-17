module
public import WeakUnits.WordFork

@[expose] public section

/-! # Reduction of arbitrary square routes on a history -/
namespace WeakUnits.Rewriting.Marked
open Orders Histories

variable {P : Rules} {Z : Three P} {E : Type}
    {s t u : Script Z E} {n m : Nat} {v : List E} {i j : E}

abbrev PathOf (s t : Script Z E) (n : Nat) := Walk labels Move n s t

theorem path_add (f : PathOf s t n) (g : PathOf t u m) : PathOf s u (m+n) := by
  induction f with
  | done => exact g
  | next a b _ ih => exact .next a b (ih g)

theorem path_cons (f : Move s t) (g : PathOf t u n) : PathOf s u (n+1) :=
  let ⟨_,_,h⟩ := f.flip
  .next f h g

theorem path_reverse (f : PathOf s t n) : PathOf t s n := by
  induction f with
  | done => exact .done _
  | next a _ _ ih =>
    rw [Nat.add_comm]
    exact path_add ih (path_cons a.reverse (.done _))

def Reach (s t : Script Z E) := ∃ n, PathOf s t n

namespace Reach
theorem refl (s : Script Z E) : Reach s s := ⟨_,.done _⟩
theorem step (h : Move s t) : Reach s t := ⟨_,path_cons h (.done _)⟩
theorem symm (h : Reach s t) : Reach t s := let ⟨_,p⟩ := h; ⟨_,path_reverse p⟩
theorem trans (h : Reach s t) (g : Reach t u) : Reach s u :=
  let ⟨_,p⟩ := h
  let ⟨_,q⟩ := g
  ⟨_,path_add p q⟩
theorem perm (h : Reach s t) : (labels s).Perm (labels t) :=
  let ⟨_,p⟩ := h
  p.perm

end Reach

variable [DecidableEq E]

theorem reduce (p : PathOf s t n) (nd : (labels s).Nodup)
    (g : Flip i j (labels s) v) (inv : (labels t).idxOf j < (labels t).idxOf i) :
    ∃ r, labels r = v ∧ Move s r ∧ ∃ m, m < n ∧ PathOf r t m := by
  induction n using Nat.strongRecOn generalizing s i j v with
  | ind n ih =>
    cases p with
    | done => exact False.elim (Nat.lt_asymm inv (g.pair (increasing_positions nd)))
    | @next k s w _ a b f x rest =>
      let R (a b : E) := (labels t).idxOf b < (labels t).idxOf a
      have nd' := f.perm.nodup nd
      have total : ∀ i ∈ labels s, ∀ j ∈ labels s, i ≠ j → R i j ∨ R j i := by
        intro i hi j hj ne
        have perm := x.perm.trans rest.perm
        have lt : (labels t).idxOf i ≠ (labels t).idxOf j := fun e => ne (index_injective (perm.mem_iff.mp hi) (perm.mem_iff.mp hj) e)
        unfold R
        omega
      rcases f.orient nd total with front|back
      · have tr : ∀ a b c, R a b → R b c → R a c := fun _ _ _ h k => Nat.lt_trans k h
        cases front.fork tr nd g inv with
        | same e => exact ⟨_,e,f,k,Nat.lt_succ_self _,rest⟩
        | square e y w =>
          obtain ⟨r,h,j,m,l,q⟩ := ih k (by omega) rest nd' y e
          obtain ⟨z,a,b,c⟩ := w r j h
          exact ⟨z,a,b,m+1,by omega,path_cons c q⟩
        | braid e e' y y' lift =>
          obtain ⟨r,h,j,m,l,q⟩ := ih k (by omega) rest nd' y e
          rw [← h] at y'
          obtain ⟨z,u,f',a,small,p'⟩ := ih m (by omega) q (j.perm.nodup nd') y' e'
          obtain ⟨r',w',b,c,d,o⟩ := lift r z j h f' u
          exact ⟨r',b,c,a+2,by omega,path_cons d (path_cons o p')⟩
      · obtain ⟨i,j,y,e⟩ := back.flip
        obtain ⟨r,h,j,m,l,q⟩ := ih k (by omega) rest nd' y e
        obtain rfl := Move.unique nd' j f.reverse h
        obtain ⟨z,a,b,c,d,p⟩ := ih m (by omega) q nd g inv
        exact ⟨_,a,b,c,by omega,p⟩

theorem rigidity (p : PathOf s t n) (nd : (labels s).Nodup) (e : labels s = labels t) :
    s = t := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases p with
    | done => rfl
    | @next k s w _ a b f x rest =>
      have inv : (labels t).idxOf a < (labels t).idxOf b := by
        rw [← e]
        exact x.pair (increasing_positions nd)
      have nd' := f.perm.nodup nd
      obtain ⟨r,h,j,m,l,q⟩ := reduce rest nd' x.reverse inv
      obtain rfl := Move.unique nd' j f.reverse h
      exact ih m (by omega) q nd e

theorem force (nd : (labels s).Nodup) (path : Reach s t)
    (f : Flip i j (labels s) v) (g : Flip i j (labels u) (labels t)) :
    ∃ r, labels r = v ∧ Move s r := by
  obtain ⟨n,p⟩ := path
  obtain ⟨r,e,h,_⟩ := reduce p nd f (g.reverse.pair (increasing_positions (p.perm.nodup nd)))
  exact ⟨r,e,h⟩

end WeakUnits.Rewriting.Marked
