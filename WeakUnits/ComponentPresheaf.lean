module
public import WeakUnits.DiscreteProjection

@[expose] public section

/-! # The component presheaf and its restriction to a sieve -/
namespace WeakUnits.Theta
open Site
open Pasting (Simp Map TrivialFibration discrete Truncated)
variable {C : Cat} {X Y : Pre C} {R K : SetPre C} {A : Part R}
    {x y z : C.Obj}

def Pre.pi (X : Pre C) : SetPre C where
  obj x := (X.obj x).components
  res f := (X.act f).components
  ident c := Quotient.inductionOn c fun _ => congrArg (X.obj _).cls (X.ident _)
  comp f g c := Quotient.inductionOn c fun _ => congrArg (X.obj _).cls (X.comp f g _)

def Pre.toPi (X : Pre C) : Transform X X.pi.const where
  val x := (X.obj x).quotient
  natural f t := (X.act f).quotient_natural t

def Transform.pi (a : Transform X Y) : NatMap X.pi Y.pi where
  app := fun {x} => (a.val x).components
  natural f c := Quotient.inductionOn c fun _ => congrArg (Y.obj _).cls (a.natural f _)

theorem Transform.pi_square (a : Transform X Y) :
    X.toPi.thenMap a.pi.const = a.thenMap Y.toPi :=
  Transform.ext fun x _ t => ((a.val x).quotient_natural t).symm

def Transform.descend (a : Transform X K.const) : NatMap X.pi K where
  app := fun {x} => Pasting.Map.descend (D := K.obj x) (a.val x)
  natural f c := Quotient.inductionOn c fun _ => a.natural f _

theorem Transform.descend_eq (a : Transform X K.const) :
    X.toPi.thenMap a.descend.const = a :=
  Transform.ext fun x _ t => Pasting.Map.descend_eq (D := K.obj x) (a.val x) t

def Pre.Truncated (X : Pre C) := ∀ x, Pasting.Truncated (X.obj x)

def Site.ZeroOn (X : Pre C) (A : Part R) :=
  TrivialFibration (applyMap A X.toPi)

def Site.sections (K : SetPre C) (A : Part (yo z)) (t : K.obj z) :=
  (yoneda K t).label.restr (top A)

theorem Site.bij_unique (K : SetPre C) (A : Part (yo z))
    (one : Function.Injective (sections K A))
    (onto : ∀ b, ∃ t, sections K A t = b) : UniqueOn K A (full _) := by
  refine ⟨top _,?_,?_⟩
  · intro b
    obtain ⟨t,e⟩ := onto b
    exact ⟨(yoneda K t).label,e⟩
  intro p q e
  have h : sections K A p.point = sections K A q.point :=
    (congrArg (fun a => Label.restr a (top A)) p.full_label).trans
      (e.trans (congrArg (fun a => Label.restr a (top A)) q.full_label.symm))
  exact p.full_label.symm.trans ((congrArg (fun t => (yoneda K t).label)
    (one h)).trans q.full_label)

theorem Site.ZeroOn.local {A : Part (yo z)} (u : ZeroOn X A) (l : Exact X A (full _)) :
    Pasting.Truncated (X.obj z) ∧ UniqueOn X.pi A (full _) := by
  let p : Map (X.obj z) (Pasting.discrete (Label A X.pi)) :=
    (evaluate X A).thenMap (applyMap A X.toPi)
  have h : TrivialFibration p := fun i =>
    TrivialFibration.seq (p := evaluate X A) (q := applyMap A X.toPi) l.evaluate_trivial u i
  have eq : sections X.pi A = p.descend := by
    apply Pasting.Map.descend_unique
    intro t
    exact Label.ext fun f _ => (X.toPi.natural f t).symm
  have r := TrivialFibration.bijective h
  exact ⟨TrivialFibration.truncated h,bij_unique X.pi A (eq.symm ▸ r.1) (eq.symm ▸ r.2)⟩

end WeakUnits.Theta
