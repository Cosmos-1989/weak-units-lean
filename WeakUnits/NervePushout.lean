module
public import WeakUnits.NerveSteps

@[expose] public section

/-! # The universal property with the actual lower-skeleton nerve -/
namespace WeakUnits.Theta.Site
variable {C : Cat} {X K : SetPre C} {A : Part X}

theorem NatMap.ext {p q : NatMap X K} (e : ∀ {x} (s : X.obj x), p.app s = q.app s) : p = q := by
  cases p
  cases q
  cases funext fun x => funext (@e x)
  rfl

def NatMap.label (p : NatMap X K) : Label (full X) K :=
  ⟨fun s _ => p.app s,fun f s _ => p.natural f s⟩

def Label.map (p : Label A K) : NatMap A.asPre K :=
  ⟨fun t => p.val t.val t.property,fun f t => p.natural f t.val t.property⟩

def NatMap.onPart (p : NatMap A.asPre K) : Label A K :=
  ⟨fun s h => p.app ⟨s,h⟩,fun f s h => p.natural f ⟨s,h⟩⟩

end WeakUnits.Theta.Site

namespace WeakUnits.Theta.NerveStep
open Site
variable {n : Nat} {L H K : SetPre (theta n)} {I : Type} {z : (theta n).Obj}
    (s : NerveStep L H I z)

noncomputable def base : NatMap L s.domain.asPre where
  app t := ⟨s.inc.app t,s.attachment.old _ (s.start.inv.app t).property⟩
  natural f t := Subtype.ext (s.inc.natural f t)

noncomputable def cell (i : I) : NatMap (yo z) s.domain.asPre where
  app t := ⟨_,s.attachment.land i t⟩
  natural f t := Subtype.ext ((s.attachment.atCell i).natural f t)

theorem square (i : I) : (s.boundary i).seq s.base =
    ((Support.thetaSystem n).proper z).embed.seq (s.cell i) :=
  NatMap.ext fun t => Subtype.ext (s.commutes i t.val t.property)

theorem pushout (a : NatMap L K) (b : I → NatMap (yo z) K)
    (h : ∀ i, (s.boundary i).seq a = ((Support.thetaSystem n).proper z).embed.seq (b i)) :
    ∃ d : NatMap s.domain.asPre K,
      (s.base.seq d = a ∧ ∀ i, (s.cell i).seq d = b i) ∧
      ∀ e, s.base.seq e = a → (∀ i, (s.cell i).seq e = b i) → e = d := by
  let u := (s.start.to.seq a).onPart
  let v := fun i => (b i).label
  have ok : s.attachment.Agrees u v := by
    intro x i t ht
    exact congrArg (fun p : NatMap ((Support.thetaSystem n).proper z).asPre K =>
      p.app (x := x) ⟨t,ht⟩) (h i)
  obtain ⟨l,⟨r,w⟩,unique⟩ := s.attachment.pushout u v ok
  refine ⟨l.map,⟨NatMap.ext ?_,fun i => NatMap.ext (fun t => w i t)⟩,?_⟩
  · intro x t
    exact (Label.at_eq r _ (s.start.inv.app t).property).trans
      (congrArg a.app (s.start.right t))
  intro e g k
  suffices e.onPart = l from congrArg Label.map this
  apply unique
  constructor
  · apply Label.ext
    intro x t ht
    have z := congrArg (fun p => NatMap.app p (x := x) (s.start.to.app ⟨t,ht⟩)) g
    have eq : t = s.inc.app (s.start.to.app (x := x) ⟨t,ht⟩) :=
      congrArg (fun y : s.old.asPre.obj x => y.val) (s.start.left (x := x) ⟨t,ht⟩).symm
    exact (congrArg e.app (Subtype.ext eq)).trans z
  intro x i t
  exact congrArg (fun p => NatMap.app p (x := x) t) (k i)

end WeakUnits.Theta.NerveStep
