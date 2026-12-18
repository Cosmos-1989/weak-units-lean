module
public import WeakUnits.ResolutionPackets

@[expose] public section

/-! # A split augmentation and its action on local monomorphisms -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

namespace Resolution
open Ran
variable {z : C.Obj}

def collect (X : Pre C) (x : C.Obj) : Bar.Augment (elements X x).replacement (X.obj x) where
  label t := (X.act t.idx.2).app t.val
  same := by
    intro n a b f
    exact (congrArg (X.act a.idx.2).app f.property.symm).trans
      ((X.comp _ _ _).trans (congrArg (fun g => (X.act g).app b.val) f.val.triangle))
  natural u t := (X.act _).natural u t.val

def split (X : Pre C) (x : C.Obj) : (collect X x).Split where
  base t := ⟨⟨x,C.unit x⟩,t⟩
  over t := X.ident t
  natural _ _ := rfl
  initial a := ⟨⟨⟨a.idx.2,trivial,C.left _⟩,rfl⟩,fun f =>
    Subtype.ext (Forms.Over.ext ((C.left _).symm.trans f.val.triangle))⟩

def collapse (X : Pre C) (x : C.Obj) : Map ((resolve X).obj x) (X.obj x) :=
  (cells X x).inv.thenMap (collect X x).project

theorem collapse_eq (a : Cell X x n) :
    (collapse X x).app a =
      (X.act (C.mul a.leg (a.path.hom 0 n (Nat.zero_le n) (Nat.le_refl n)).val)).app a.simplex := by
  have h := (collect X x).value ((elements X x).build (packet a)) n (Nat.le_refl _)
  exact h.symm.trans (congrArg (fun t : (elements X x).Packet n =>
    (X.act t.path.last.2).app t.last) ((elements X x).read_build (packet a)))

def augment (X : Pre C) : Transform (resolve X) X where
  val := collapse X
  natural := by
    intro x y n f a
    change Cell X y n at a
    erw [collapse_eq,collapse_eq,X.comp]
    exact congrArg (fun g => (X.act g).app a.simplex) (C.assoc _ _ _)

theorem equiv (X : Pre C) (x : C.Obj) : HEquiv ((augment X).val x) :=
  (HEquiv.of_iso (cells X x).symm).comp (.of_contract (split X x).contraction)

theorem square (a : Transform X Y) :
    (lift a).thenMap (augment Y) = (augment X).thenMap a := by
  apply Transform.ext
  intro x n s
  change Cell X x n at s
  change (collapse Y x).app (s.post a) = (a.val x).app ((collapse X x).app s)
  rw [collapse_eq,collapse_eq]
  exact (a.natural _ _).symm

theorem valid (a : Transform X Y) (h : Mono a) (k : InjectiveFibrant T)
    (e : TrivialFibration (a.into T)) : TrivialFibration ((lift a).into T) := by
  apply (KanFibration.trivial_iff (kan (monic h) k)).mpr
  apply HEquiv.cancel_left (into_equiv (equiv Y) k)
  have l := (HEquiv.of_trivial e).comp (into_equiv (equiv X) k)
  change HEquiv (((augment X).thenMap a).into T) at l
  rw [← square] at l
  exact l

end Resolution

end
end Entire
end Positive
end WeakUnits.Theta
