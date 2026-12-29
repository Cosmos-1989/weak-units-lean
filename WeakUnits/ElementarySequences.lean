module
public import WeakUnits.SingleGeneratorLaw

@[expose] public section

/-! # Normalization by any choice of maximal lowered generator -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

/-- A complete deletion sequence includes the actual intermediate labels.
At each move the indicated maximal generator is lowered and the new label
pulls back to the old one. A terminal label preserves all generators. -/
inductive Sequence (X : SetPre (theta n)) : {x y : (theta n).Obj} →
    X.obj x → (theta n).hom x y → X.obj y → Nat → Prop
  | stop {x : (theta n).Obj} (a : X.obj x) (done : OnGenerators X a) :
      Sequence X a ((theta n).unit x) a 0
  | step {x y z g : (theta n).Obj} {a : X.obj x} {b : X.obj y} {c : X.obj z}
      {d : (theta n).hom x y} {p : (theta n).hom y z} {k : Nat}
      (i : (theta n).hom g x) (hg : (Support.thetaSystem n).globe g)
      (hi : (Support.thetaSystem n).inert i) (hm : Maximal i)
      (l : Lowered X (X.res i a)) (h : Removes i d) (e : X.res d b = a)
      (more : Sequence X b p c k) : Sequence X a ((theta n).mul d p) c (k+1)

variable {a : X.obj x} {b : X.obj y} {p : (theta n).hom x y} {k : Nat}

theorem sound (s : Sequence X a p b k) :
    Split p ∧ OnGenerators X b ∧ X.res p b = a ∧
      (Support.thetaSystem n).size x = (Support.thetaSystem n).size y + k := by
  induction s with
  | stop a h => exact ⟨⟨_,(theta n).left _⟩,h,X.ident _,rfl⟩
  | step i _ _ _ _ h e _ ih =>
    obtain ⟨u,v,l,t⟩ := ih
    refine ⟨Collapse.compose h.split u,v,?_,?_⟩
    · rw [← X.comp,l,e]
    rw [h.rank,t]
    omega

theorem can_delete (k : Effective X)
    {i : (theta n).hom g x} (hg : (Support.thetaSystem n).globe g)
    (hi : (Support.thetaSystem n).inert i) (m : Maximal i)
    (e : Lowered X (X.res i a)) :
    ∃ (z : (theta n).Obj) (d : (theta n).hom x z), Removes i d ∧ Factors d X a := by
  obtain ⟨z,d,r⟩ := delete i hg hi m (Nat.lt_of_le_of_lt (Nat.zero_le _) e)
  exact ⟨z,d,r,(effective_quotient r.split k).mp (exact_step r e)⟩

theorem normalize (e : Effective X) (a : X.obj x) :
    ∃ (y : (theta n).Obj) (p : (theta n).hom x y) (b : X.obj y) (k : Nat),
      Sequence X a p b k := by
  induction l : (Support.thetaSystem n).size x using Nat.strongRecOn generalizing x with
  | ind l ih =>
    by_cases u : OnGenerators X a
    · exact ⟨_,_,a,0,.stop a u⟩
    obtain ⟨g,i,hg,hi,m,t⟩ := maximal_loss e u
    obtain ⟨z,d,r,b,v,_⟩ := can_delete e hg hi m t
    have k := r.rank
    obtain ⟨y,p,c,j,s⟩ := ih ((Support.thetaSystem n).size z) (by omega) b rfl
    exact ⟨y,_,c,j+1,.step i hg hi m t r v s⟩

theorem prescribed (e : Effective X) {i : (theta n).hom g x}
    (hg : (Support.thetaSystem n).globe g) (hi : (Support.thetaSystem n).inert i)
    (m : Maximal i) (t : Lowered X (X.res i a)) :
    ∃ (z : (theta n).Obj) (d : (theta n).hom x z) (v : X.obj z)
      (y : (theta n).Obj) (q : (theta n).hom z y) (b : X.obj y) (k : Nat),
      Removes i d ∧ X.res d v = a ∧ Sequence X v q b k ∧
        Sequence X a ((theta n).mul d q) b (k+1) := by
  obtain ⟨z,d,r,v,l,_⟩ := can_delete e hg hi m t
  obtain ⟨y,p,b,j,s⟩ := normalize e v
  exact ⟨z,d,v,y,p,b,j,r,l,s,.step i hg hi m t r l s⟩

end Quotients
end
end WeakUnits.Theta.Dimension
