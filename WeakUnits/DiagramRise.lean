module
public import WeakUnits.IndexedGenerators
public import WeakUnits.AllSubdomains

@[expose] public section

/-! # Changing the site preserves precisely the stable subpresheaves -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Ordinary Indexed
noncomputable section
open Site.PathRestriction (Solves)
variable {J : Category.{0,0}} {C D E : Cat}
    {M : Source J C} {Z : Source J D} {W : Source J E}

def Sends {X Y : SetPre C} (f : NatMap X Y) (A : Part X) (B : Part Y) : Prop :=
  ∀ {x} (t : X.obj x), A.has t → B.has (f.app t)

/-- The arrow test applies to any domains at its two ends, even if they
are not the values of a single global family. -/
structure Rise (M : Source J C) (Z : Source J D) where
  part : ∀ a, Part (M.obj a) → Part (Z.obj a)
  injective : ∀ a, Function.Injective (part a)
  onto : ∀ a, Function.Surjective (part a)
  below : ∀ a A B, Below (part a A) (part a B) ↔ Below A B
  arrow : ∀ {a b} (f : J.Hom a b) A B,
    Sends (Z.res f) (part b A) (part a B) ↔ Sends (M.res f) A B

namespace Rise
variable (H : Rise M Z)

def seq (I : Rise Z W) : Rise M W where
  part a P := I.part a (H.part a P)
  injective a _ _ h := H.injective a (I.injective a h)
  onto a p := by
    obtain ⟨q,rfl⟩ := I.onto a p
    obtain ⟨t,rfl⟩ := H.onto a q
    exact ⟨t,rfl⟩
  below _ _ _ := (I.below _ _ _).trans (H.below _ _ _)
  arrow f _ _ := (I.arrow f _ _).trans (H.arrow f _ _)

def push (d : Parts M) : Parts Z where
  part a := H.part a (d.part a)
  stable f _ h := (H.arrow f _ _).mpr (fun _ => d.stable f) _ h

theorem ext {a b : Parts M} (h : ∀ j, a.part j = b.part j) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

theorem one : Function.Injective H.push := fun _ _ h =>
  ext fun a => H.injective a (congrArg (fun t => Parts.part t a) h)

theorem all : Function.Surjective H.push := by
  intro w
  have e (a) := H.onto a (w.part a)
  let p := fun a => Classical.choose (e a)
  have u (a) : H.part a (p a) = w.part a := Classical.choose_spec (e a)
  refine ⟨⟨p,?_⟩,ext u⟩
  intro a b x f t h
  have v : Sends (Z.res f) (H.part b (p b)) (H.part a (p a)) := by
    rw [u,u]
    exact fun _ => w.stable f
  exact (H.arrow f _ _).mp v _ h

end Rise

end
end WeakUnits.Theta.Positive.PureSite.Extension
