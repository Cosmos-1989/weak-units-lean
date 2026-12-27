module
public import WeakUnits.NativeSystem

@[expose] public section

/-! # Restricting two strings with common nodes and equal selected entries -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive
namespace Native

namespace String
variable {J : Cat} {W : Wide J} {x y : J.Obj} {N : System A.next W}
    {u v w z : A.X a} {h : d < 4}

variable {m : Nat} {Z R : Fin m → J.Obj} {F : Shape J} {l k : Nat}
    (s : String N a ⟨m,Z⟩) (t : String N a ⟨m,R⟩)
    (e : ∀ j p, s.node j p = t.node j p)

include e

theorem same_read (h : d < 4) (p : l < k) (q : k ≤ m) (f : Pick W ⟨m,Z⟩ x l k)
    (g : Pick W ⟨m,R⟩ x l k) (b : ∀ j u v, HEq (s.entry j (f j u v)) (t.entry j (g j u v))) :
    HEq (s.read h l k p q f) (t.read h l k p q g) := by
  cases s with | mk node u =>
  cases t with | mk other v =>
  obtain rfl : node = other := funext fun j => funext fun p => e j p
  apply heq_of_eq
  induction p with
  | refl =>
    rw [singleton,singleton]
    exact eq_of_heq (b ⟨l,q⟩ _ _)
  | @step j p ih =>
    rw [snoc _ _ p,snoc _ _ p]
    exact pairEq ((N.atShape x).op (high h _ _ _))
      (ih (Nat.le_of_lt q) (f.clip (Nat.le_refl _) (Nat.le_succ _))
        (g.clip (Nat.le_refl _) (Nat.le_succ _)) (fun _ _ _ => b _ _ _))
      (eq_of_heq (b ⟨j,q⟩ _ _))

theorem same_along (h : d < 4) (f : Theta.Hom F ⟨m,Z⟩) (g : Theta.Hom F ⟨m,R⟩)
    (p : W.step.has f) (q : W.step.has g) (u : f.outer = g.outer)
    (v : ∀ j k a b, HEq (s.entry k ⟨f.inner j k a,p.2 _ _ _⟩)
      (t.entry k ⟨g.inner j k b,q.2 _ _ _⟩)) :
    s.along h f p = t.along h g q := by
  cases f
  cases g
  cases u
  refine ext (fun i _ => e _ _) ?_
  intro j
  exact same_read s t e h (p.1.step j) _ (picked _ p j) (picked _ q j)
    (fun _ _ _ => v _ _ _ _)

end String

end Native
end
end WeakUnits.Cells
