module
public import WeakUnits.PureRefinementDescent

@[expose] public section

/-! # Grading cells and decomposing composite cells after one nerve step -/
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

namespace Arity
variable (r : Arity (headLayer N))

def weight (N : System A.next (site n)) (r : Arity (headLayer N)) {a : B}
    (s : String N a (susp (topGlobe n).obj)) :=
  r.count (readBead N _ s).2

theorem weight_mul (p : S.P i a b c) (s : String N a (susp (topGlobe n).obj))
    (t : String N b (susp (topGlobe n).obj)) :
    weight N r (String.mul p s t) = weight N r s + weight N r t := by
  obtain ⟨_,_,v,rfl⟩ := as_bead s
  obtain ⟨_,_,w,rfl⟩ := as_bead t
  rw [bead_mul]
  exact r.sum (low p _ _ _ _) v w

def raised (h : d < 4) (r : Arity (headLayer N)) : Arity (headLayer (grow h N)) where
  count := weight N r
  pos s := r.pos (readBead N _ s).2
  sum p x y := weight_mul r p x y

theorem raised_bead (h : d < 4) (s : (headLayer N).X e) :
    (raised h r).count (bead (N := N) s) = r.count s := rfl

theorem raised_total (h : d < 4) (P : Profile n) (s : (N.atShape P.shape).X e) :
    (raised h r).count (total (grow h N) P.one (bead (N := N) s)) =
      r.count (total N P s) :=
  congrArg (raised h r).count (total_bead h P s)

end Arity

theorem Decomposes.step {r : Arity (headLayer N)} (h : d < 4) (g : Decomposes N r) :
    Decomposes (grow h N) (Arity.raised h r) := by
  intro a x
  obtain ⟨u,v,s,rfl⟩ := as_bead (N := N) (x := (topGlobe n).obj) x
  intro z
  rcases g s z with ⟨i,b,c,p,x,y,e⟩ | ⟨P,k,t,e⟩
  · subst s
    cases p with
    | low p => exact Or.inl ⟨_,_,_,p,bead (N := N) x,bead (N := N) y,bead_mul p x y⟩
    | top t =>
      obtain rfl : i = ⟨d,h⟩ := Fin.ext t
      exact Or.inr ⟨_,(Profile.disk n).pair,bin (N := N) x y,total_bin h x y⟩
  · subst s
    exact Or.inr ⟨_,Profile.single k,bead (N := N) t,total_bead h P t⟩

end Native
end
end WeakUnits.Cells
