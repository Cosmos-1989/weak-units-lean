module
public import WeakUnits.BoundedLabels
public import WeakUnits.SimplicialPullback

@[expose] public section

/-! # Cartesian correspondence between two pullbacks with the same indexing object -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {A : Simp} {a : Map A B} {u : Map A C} {p : Map X C} {q : Map Y B}

structure Correspondence (a : Map A B) (u : Map A C) (p : Map X C) (q : Map Y B) where
  send : Map (Fork.obj u p) Y
  over : ∀ {n} (z : Fork.Pair u p n), a.app z.fst = q.app (send.app z)
  recover : Map (Fork.obj a q) X
  under : ∀ {n} (z : Fork.Pair a q n), u.app z.fst = p.app (recover.app z)
  back : ∀ {n} (z : Fork.Pair u p n), recover.app ⟨z.fst,send.app z,over z⟩ = z.snd
  forth : ∀ {n} (z : Fork.Pair a q n), send.app ⟨z.fst,recover.app z,under z⟩ = z.snd

def across (a : Map A B) (f : Map B C) (p : Map X C) :
    Correspondence a (a.thenMap f) p (Fork.first f p) where
  send := ⟨fun z => ⟨a.app z.fst,z.snd,z.meet⟩,fun h _ => Fork.Pair.ext (a.natural h _) rfl⟩
  over _ := rfl
  recover := (Fork.last _ _).thenMap (Fork.last f p)
  under z := (congrArg f.app z.meet).trans z.snd.meet
  back _ := rfl
  forth z := Fork.Pair.ext z.meet rfl

theorem sized_pull (h : Sized V p) (f : Map B C) : Sized V (Fork.first f p) := by
  obtain ⟨t,r⟩ := h
  exact ⟨fun z => t z.snd, fun x y l k =>
    Fork.Pair.ext l (r _ _ (x.meet.symm.trans ((congrArg f.app l).trans y.meet)) k)⟩

def Extends (V : Type) (a : Map A B) (u : Map A C) (p : Map X C) : Prop :=
  ∃ (Y : Simp) (q : Map Y B), Fills q ∧ Sized V q ∧ Nonempty (Correspondence a u p q)

theorem extends_along (h : Fills p) (k : Sized V p) (a : Map A B) (f : Map B C) :
    Extends V a (a.thenMap f) p :=
  ⟨_,Fork.first f p,fun n i l w => Fork.liftsFirst (h n i l w),
    sized_pull k f,⟨across a f p⟩⟩

end
end WeakUnits.Pasting.Horn.Classifier
