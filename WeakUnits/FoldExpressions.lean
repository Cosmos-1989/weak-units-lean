module
public import WeakUnits.ProductsOfSlots
public import WeakUnits.SpaceAssembly

@[expose] public section

/-! # Iterated expressions over all intervals of composable factors -/

namespace WeakUnits.Rewriting.Marked
open Cutting Words
variable {P : Rules} {Z : Three P} {a b : Cell3 Z} {d : Axis}
noncomputable section
namespace Register

open Assembly
variable {I : Type} {b₀ : I → Cell3 Z} {S T : I → Prop} {X Y : Assembly Z}
  {m l : (I → Cell3 Z) → Cell3 Z}

open Interval Theta Pasting
variable {A : Category (Cell3 Z)} {n : Nat}

structure Direction (A : Category (Cell3 Z)) (d : Axis) : Prop where
  zero : ∀ o, (A.unit o).count = 0
  fits : ∀ x y, A.dst x = A.src y → d.Fits x.src y.src
  mul : A.mul = d.lower

namespace Direction
variable (L : Direction A d) (p : Chain A n)
    {P₀ : Fin n → I → Prop} {v : Fin n → (I → Cell3 Z) → Cell3 Z}
include L

theorem interval (reg : ∀ k, Built (p.edge k) b₀ (P₀ k) (v k))
    (disjoint : ∀ k l j, P₀ k j → P₀ l j → k = l)
    (i j a t) : Built (p.part i j a t) b₀
      (fun w => ∃ k : Fin n, i ≤ k.val ∧ k.val < j ∧ P₀ k w)
      (fun s => p.eval i j a t (fun k => v k s)) := by
  induction a with
  | refl =>
    have z : (fun w => ∃ k : Fin n, i ≤ k.val ∧ k.val < i ∧ P₀ k w) = fun _ => False :=
      funext fun _ => propext ⟨fun ⟨_,u,t,_⟩ => Nat.not_lt_of_ge u t,False.elim⟩
    simp only [z,Chain.vertices,Chain.eval_nil]
    exact Built.idle b₀ (L.zero _)
  | @step j a ih =>
    let k : Fin n := ⟨j,t⟩
    have f := p.join i j (j+1) a (Nat.le_succ _) t
    have z (x : I) : (∃ u : Fin n, i ≤ u.val ∧ u.val < j ∧ P₀ u x) → P₀ k x → False := by
      rintro ⟨u,_,g,h⟩ w
      have eq := disjoint u k x h w
      subst u
      exact Nat.lt_irrefl _ g
    have r : (fun x => ∃ l : Fin n, i ≤ l.val ∧ l.val < j.succ ∧ P₀ l x) =
        fun x => (∃ l : Fin n, i ≤ l.val ∧ l.val < j ∧ P₀ l x) ∨ P₀ k x := by
      funext x
      apply propext
      constructor
      · rintro ⟨l,m,g,w⟩
        by_cases e : l.val = j
        · exact .inr ((show l = k from Fin.ext e) ▸ w)
        exact .inl ⟨l,m,by omega,w⟩
      rintro (⟨l,m,g,w⟩|w)
      · exact ⟨l,m,Nat.lt_succ_of_lt g,w⟩
      exact ⟨k,a,Nat.lt_succ_self _,w⟩
    rw [r,← f.2]
    simp only [Chain.eval_step p i j a t,L.mul]
    exact (ih (Nat.le_of_lt t)).pair (reg k) (L.fits _ _ f.1) z

theorem total (reg : ∀ k, Built (p.edge k) b₀ (P₀ k) (v k))
    (disjoint : ∀ k l j, P₀ k j → P₀ l j → k = l) (covers : ∀ j, ∃ k, P₀ k j) :
    Built p.total b₀ (fun _ => True) (fun s => p.all (fun k => v k s)) := by
  have u : (fun _ : I => True) =
      fun w => ∃ k : Fin n, 0 ≤ k.val ∧ k.val < n ∧ P₀ k w := by
    funext w
    obtain ⟨k,h⟩ := covers w
    exact propext ⟨fun _ => ⟨k,Nat.zero_le _,k.isLt,h⟩,fun _ => trivial⟩
  rw [u]
  exact L.interval p reg disjoint _ _ _ _

end Direction

end Register
end
end WeakUnits.Rewriting.Marked
