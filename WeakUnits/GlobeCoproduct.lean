module
public import WeakUnits.NervePushout
public import WeakUnits.EnrichedAttachment

@[expose] public section

/-! # Coproducts of generator globes and attaching boundaries on the common site -/

namespace WeakUnits.Theta
open Site
noncomputable section

namespace NerveStep
variable {C : Cat} {P Q : SetPre C} {I : Type}

/-- One summand for each generator, without identifying repeated faces. -/
def copies (I : Type) (P : SetPre C) : SetPre C where
  obj x := Σ _ : I, P.obj x
  res f q := ⟨q.1,P.res f q.2⟩
  ident q := congrArg (Sigma.mk q.1) (P.ident q.2)
  comp f g q := congrArg (Sigma.mk q.1) (P.comp f g q.2)

def summand (i : I) (P : SetPre C) : NatMap P (copies I P) :=
  ⟨fun t => ⟨i,t⟩,fun _ _ => rfl⟩

def combine (f : I → NatMap P Q) : NatMap (copies I P) Q :=
  ⟨fun t => (f t.1).app t.2,fun g t => (f t.1).natural g t.2⟩

theorem coproduct (P : SetPre C) {T : Pre C} (f : I → Transform P.const T) :
    ∃ g : Transform (copies I P).const T,
      (∀ i, (summand i P).const.thenMap g = f i) ∧
      ∀ h, (∀ i, (summand i P).const.thenMap h = f i) → h = g := by
  refine ⟨⟨fun x => ⟨fun t => ((f t.1).val x).app t.2,
    fun u t => ((f t.1).val x).natural u t.2⟩,fun g t => (f t.1).natural g t.2⟩,
    fun _ => rfl,?_⟩
  intro h e
  exact Transform.ext fun x m t => congrArg (fun v : Transform P.const T =>
    (v.val x).app (m := m) t.2) (e t.1)

variable {n : Nat} {L H : SetPre (theta n)} {z : (theta n).Obj}
    (s : NerveStep L H I z)

abbrev walls := combine s.boundary
abbrev globes := combine s.cell

def rims (I : Type) (z : (theta n).Obj) :
    NatMap (copies I ((Support.thetaSystem n).proper z).asPre) (copies I (yo z)) :=
  ⟨fun q => ⟨q.1,q.2.val⟩,fun _ _ => rfl⟩

theorem rims_mono : SmallObject.Mono (rims I z).const := by
  intro x m
  rintro ⟨i,t⟩ ⟨j,u⟩ a
  obtain ⟨rfl,w⟩ := Sigma.mk.inj a
  exact congrArg (Sigma.mk i) (Subtype.ext (eq_of_heq w))

theorem old_domain_iff {x} (d : s.domain.asPre.obj x) :
    s.old.has d.val ↔ ∃ v, s.base.app v = d := by
  constructor
  · intro h
    exact ⟨s.start.to.app (x := x) ⟨d.val,h⟩,Subtype.ext
      (congrArg (fun t : s.old.asPre.obj x => t.val) (s.start.left (x := x) ⟨d.val,h⟩))⟩
  rintro ⟨v,rfl⟩
  exact (s.start.inv.app v).property

theorem square_mono : SmallObject.Mono s.base.const := by
  intro x _ u v e
  exact (s.start.right u).symm.trans
    ((congrArg s.start.to.app (Subtype.ext (congrArg (fun t : s.domain.asPre.obj x => t.val) e))).trans (s.start.right v))

end NerveStep
end
end WeakUnits.Theta
