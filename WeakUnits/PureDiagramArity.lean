module
public import WeakUnits.IntervalArity

@[expose] public section

/-! # Proper factors have strictly fewer generating occurrences -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

variable {P Q : Profile n} {N : System A.next (site n)} {h : d < 4}

open Family.Mark
open Native.String
variable {u v w z : A.X a} {e : A.Ends}

variable {r : Arity (headLayer N)}

theorem Measured.step (h : d < 4) (v : Measured N r) :
    Measured (grow h N) (Arity.raised h r) := by
  intro R f p a s g
  apply Nat.lt_of_not_ge
  intro b
  apply g
  let F : Theta.Hom (susp (topGlobe n).obj) R.outer := f
  have q : (site n).step.has F := p
  have k := String.covers (R := R) (N := N) (a := a) s h r
    (q.1.step (0 : Fin 1)) (F.outer.bound 1 (Nat.le_refl _))
    (picked F q (0 : Fin 1)) v b
  refine ⟨⟨k.1,k.2.1⟩,?_⟩
  intro i j c
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact k.2.2 j c.1 c.2

theorem Nontrivial.pair (h : d < 4) (r : Arity (headLayer N))
    (s : String N a (rep (topGlobe n).obj 2)) :
    1 < (Arity.raised h r).count (total (grow h N) (Profile.disk n).two s) := by
  obtain ⟨_,_,_,x,y,rfl⟩ := as_bin s
  have e := (congrArg (Arity.raised h r).count (total_bin (N := N) h x y)).trans
    (r.sum (high h _ _ _) x y)
  exact Nat.lt_of_lt_of_eq (Nat.add_le_add (r.pos x) (r.pos y)) e.symm

theorem Nontrivial.step (h : d < 4) (v : Nontrivial N r) :
    Nontrivial (grow h N) (Arity.raised h r) := by
  intro R k a s
  by_cases l : R.outer.len ≤ 1
  · obtain ⟨Y,rfl⟩ := Profile.short l
    obtain ⟨_,_,x,rfl⟩ := as_bead (N := N) (x := Y.shape) s
    exact Nat.lt_of_lt_of_eq (v (Profile.unone k) x) (Arity.raised_total r h Y x).symm
  obtain ⟨f,p,t⟩ := R.binary (Nat.lt_of_not_ge l)
  exact Nat.lt_of_lt_of_eq (pair h r (((grow h N).pull f p).val _ s))
    (congrArg (Arity.raised h r).count
      (total_active (N := grow h N) (P := (Profile.disk n).two) (Q := R) f p t s))

end Native
end
end WeakUnits.Cells
