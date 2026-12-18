module
public import WeakUnits.BoundaryInteriors
public import WeakUnits.LiftAttachment

@[expose] public section

/-! # The separated attaching pair has the same presentation order and passes the Segal test -/
namespace WeakUnits.Theta
open Site
namespace Unfold
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {A : Part K}

variable {I : CutMaps.Thin} (D : Presentation S A I)

theorem outside (i : I.Obj) : ¬ A.has (D.label i) := by
  intro h
  have g : A.has (K.res (C.unit _) (D.label i)) := A.stable _ h
  exact (D.boundary i _).mp g (S.active_id _)

def presentation : Presentation S (rim A) I where
  rank := D.rank
  depth := D.depth
  bound := D.bound
  order := D.order
  src := D.src
  label i := interior (D.label i) (outside D i)
  nonglobe := D.nonglobe
  preserves i := preserves _ (D.preserves i)
  boundary i {_} f := by
    change A.has ((forget A).app ((obj A).res f (interior _ _))) ↔ _
    rw [(forget A).natural,project]
    exact D.boundary i f
  refines i j := (D.refines i j).trans (exists_congr fun _ => face.symm)
  thin := by
    intro i x b nd out f g e k
    apply D.thin i _ (reduced b out nd) out
    · have h := congrArg (forget A).app e
      rw [(forget A).natural,project] at h
      exact h
    have h := congrArg (forget A).app k
    rw [(forget A).natural,project] at h
    exact h
  cover := by
    intro x b nd out h
    obtain ⟨i,e⟩ := D.cover _ (reduced b out nd) out h
    obtain ⟨s,t⟩ := Sigma.mk.inj e
    refine ⟨i,Sigma.ext s ?_⟩
    have he {z t} (a : K.obj z) (b : (obj A).obj t) (k : ¬ A.has a) (o : ¬ (rim A).has b)
        (g : z = t) (l : HEq a ((forget A).app b)) : HEq (interior a k) b := by
      subst t
      cases eq_of_heq l
      exact heq_of_eq (recover _ o)
    exact he _ _ _ out s t
  initial := by
    intro x b nd out g i
    obtain ⟨d,e⟩ := D.initial _ (reduced b out nd) out g i
    exact ⟨d,inj out (by rw [(forget A).natural,project,e])⟩

theorem test {n} {K : SetPre (theta n)} {A : Part K}
    (D : Presentation (Support.thetaSystem n) A I) (c : Join.Conical I) :
    SegalTest (rim A) (full (obj A)) :=
  fun fib ret seg => (presentation D).exact (Collapse.thetaClosed n) c fib
    (cylinders_of_retracts ret) seg
end Unfold
end WeakUnits.Theta
