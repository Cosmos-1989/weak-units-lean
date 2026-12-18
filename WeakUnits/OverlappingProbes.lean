module
public import WeakUnits.ImageDescent

@[expose] public section

/-! # Overlapping positive probes and the fibration criterion for their joint restriction -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Probes
open Pasting (SimpIso)
open Pasting.Families (pi)
variable {I : Type} {D : I → C.Obj}

variable (f : ∀ i, C.hom (D i) x) (h : ∀ i, W.has (f i))
    (p : Map (P.obj x) K) (b : ∀ i, Map K (P.obj (D i)))

def evaluations : Map K ((family W D).maps P) :=
  (show Map K (pi fun i => P.obj (D i)) from
    ⟨fun z i => (b i).app z,fun u z => funext fun i => (b i).natural u z⟩).thenMap (write D P)

def Agree (W : Wide C) {P : Space W} (b : ∀ i, Map K (P.obj (D i))) : Prop :=
  ∀ {m y} (z : K.obj m) (i j : I) (r : C.hom y (D i)) (s : C.hom y (D j))
    (l : W.has r) (k : W.has s), C.mul r (f i) = C.mul s (f j) →
      (P.act r l).app ((b i).app z) = (P.act s k).app ((b j).app z)

include h in
theorem overlaps (k : Fibrant P) (l : ∀ {n} (s t : K.obj n),
    (∀ i, (b i).app s = (b i).app t) → s = t)
    (a : Agree f W (P := P) b)
    (v : ∀ {n} (z : (P.obj x).obj n) i, (b i).app (p.app z) = (P.act (f i) (h i)).app z) :
    KanFibration p := by
  apply Range.fibration (maps f h) k p (single x P).inv
    (TrivialFibration.kan (single x P).symm.trivial) (evaluations (P := P) b)
  · intro n s t e
    apply l
    intro i
    exact congrFun (((yoneda D P).right (fun j => (b j).app s)).symm.trans
      ((congrArg (yoneda D P).to.app e).trans ((yoneda D P).right (fun j => (b j).app t)))) i
  · intro n t y m r s u e
    obtain ⟨i,g,d⟩ := r
    obtain ⟨j,r,w⟩ := s
    have q : C.mul g (f i) = C.mul r (f j) :=
      congrArg (fun z : Entry W (fun _ : Unit => x) y => z.2.val) e
    exact (congrArg (P.act g d).app ((b i).natural u t).symm).trans
      ((a (K.act u t) i j g r d w q).trans (congrArg (P.act r w).app ((b j).natural u t)))
  · apply Map.ext
    intro n t
    apply Mor.ext
    rintro y m ⟨⟨i,g,d⟩,u⟩
    exact (congrArg (fun r => (P.act g d).app ((P.obj _).act u r)) (v t i)).trans
      ((congrArg (P.act g d).app ((P.act _ (h i)).natural u t).symm).trans
        (P.comp g (f i) d (h i) _))

end Probes
end Positive
end WeakUnits.Theta
