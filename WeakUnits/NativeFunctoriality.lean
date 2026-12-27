module
public import WeakUnits.NativeAction

@[expose] public section

/-! # Functoriality by flattening nested nonempty intervals -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

variable {N : System A.next W} {M : System A'.next W} {h : d < directions}

namespace String
variable {l m u : Nat}

variable (h : d < directions) (g : Theta.Hom Y Z) (p : W.step.has g) (r : String N a Z)

theorem along_entry (j : Fin Y.len)
    (e : {f : J.hom x (Y.slot j) // W.has f})
    (v : Pick W Z x (g.outer.atV j.val (Nat.le_of_lt j.isLt)) (g.outer.atV (j.val+1) j.isLt))
    (b : ∀ k i s, (v k i s).val = J.mul e.val (g.inner j k ⟨i,s⟩)) :
    (r.along h g p).entry j e =
      r.read h _ _ (p.1.step j) (g.outer.bound _ j.isLt) v :=
  r.pull_read h e.val e.property _ _ (picked g p j) v b

theorem along_read (s : l < u) (w : u ≤ Y.len) (e : Pick W Y x l u)
    (v : Pick W Z x (g.outer.atV l (Nat.le_trans (Nat.le_of_lt s) w)) (g.outer.atV u w))
    (b : ∀ j i t k a z (c : Cross g.outer j k), (v k a z).val =
      J.mul (e j i t).val (g.inner j k c)) :
    (r.along h g p).read h l u s w e =
      r.read h _ _ (p.1 _ _ _ _ s) (g.outer.bound _ w) v := by
  induction s with
  | refl =>
    rw [singleton]
    exact along_entry h g p r ⟨l,w⟩ _ v (fun k i s => b ⟨l,w⟩ _ _ k i s ⟨i,s⟩)
  | @step j z ih =>
    have t := p.1.step ⟨j,w⟩
    have u := p.1 l j (Nat.le_trans (Nat.le_of_lt z) (Nat.le_of_lt w)) (Nat.le_of_lt w) z
    rw [snoc _ _ z,← split _ _ u t]
    refine pairEq _ (ih (Nat.le_of_lt w) _ _ ?_) (along_entry h g p r ⟨j,w⟩ _ _ ?_)
    · exact fun k i a l x y s => b k i (Nat.lt_succ_of_lt a) l _ _ s
    · exact fun k i a => b ⟨j,w⟩ (Nat.le_of_lt z) (Nat.lt_succ_self j) k _ _ ⟨i,a⟩

theorem along_comp (f : Theta.Hom X Y) (q : W.step.has f) :
    (r.along h g p).along h f q = r.along h (Theta.mul f g) (W.step.comp q p) := by
  refine ext (fun _ _ => rfl) ?_
  intro j
  apply heq_of_eq
  exact along_read h g p r (q.1.step j) (f.outer.bound _ j.isLt) (picked f q j)
    (picked _ (W.step.comp q p) j)
    (fun a i t k b z s => Theta.component f g j a k ⟨i,t⟩ s ⟨b,z⟩)

end String
end Native
end
end WeakUnits.Cells
