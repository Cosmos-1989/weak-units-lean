module
public import WeakUnits.DescentReduction
public import WeakUnits.ThetaGenerators

@[expose] public section

/-! # Carrying a monic attachment to the ambient site -/
namespace WeakUnits.Theta.Site.Attachment
variable {C D : Cat} {X : SetPre C} {A B : Part X} {I : Type} {Y Z : I → SetPre C}
    {U : ∀ i, Part (Y i)} {V : ∀ i, Part (Z i)}
    (g : Attachment A B Y U)

def pull (F : Fun D C) :
    Attachment (A.pull F) (B.pull F) (fun i => (Y i).pull F) (fun i => (U i).pull F) where
  atCell i := (g.atCell i).pull F
  old := Below.pull g.old F
  land := fun i s => g.land i s
  boundary := fun i s => g.boundary i s
  cover := fun s h k => g.cover s h k
  separate := fun i j s t h k e => g.separate i j s t h k e

def relabel (e : ∀ i, SetIso (Z i) (Y i)) (h : ∀ i, (e i).Takes (V i) (U i)) :
    Attachment A B Z V where
  atCell i := (e i).to.seq (g.atCell i)
  old := g.old
  land i s := g.land i _
  boundary i s := (g.boundary i _).trans (h i s).symm
  cover := by
    intro x s t k
    obtain ⟨i,u,rfl⟩ := g.cover s t k
    exact ⟨i,(e i).inv.app u,congrArg (g.atCell i).app ((e i).right u)⟩
  separate := by
    intro x i j s t a b k
    obtain ⟨rfl,v⟩ := Sigma.mk.inj (g.separate i j _ _
      (fun z => a ((h i s).mpr z)) (fun z => b ((h j t).mpr z)) k)
    have q := (e i).left s
    rw [eq_of_heq v,(e i).left] at q
    rw [q]

end WeakUnits.Theta.Site.Attachment

namespace WeakUnits.Theta
open Site
variable {n : Nat} {X : SetPre (theta n)} {A B : Part X}
  {I : Type} {z : (theta n).Obj}

abbrev Globes (A B : Part X) (I : Type) (z : (theta n).Obj) :=
  Attachment A B (fun _ : I => yo z) (fun _ => (Support.thetaSystem n).proper z)

noncomputable def Globes.raise (g : Globes A B I z) :
    Globes (A.pull (Reduction.top n).r) (B.pull (Reduction.top n).r) I
      ((Reduction.top n).i.obj z) :=
  (g.pull (Reduction.top n).r).relabel
    (fun _ => ((Reduction.top n).representable _).symm)
    (fun _ => SetIso.Takes.reverse (Reduction.boundary n z))

/-- The exact lifting test for a horizontal monomorphism at every local target. -/
def SegalTest (A B : Part X) :=
  ∀ {T : Pre (theta n)}, Descent.Injective T → LiftsRetracts T →
    (Support.thetaSystem n).Segal T → Exact T A B

theorem SegalTest.raise (h : SegalTest A B) :
    SegalTest (A.pull (Reduction.top n).r) (B.pull (Reduction.top n).r) := by
  intro T fib ret seg
  exact ((Reduction.top n).exact_iff (T := T)
    (h (Descent.restrict _ fib) ((Reduction.top n).retracts ret) (Reduction.segal n seg)).choose).mpr
      (h (Descent.restrict _ fib) ((Reduction.top n).retracts ret) (Reduction.segal n seg))

end WeakUnits.Theta
