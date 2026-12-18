module
public import WeakUnits.YonedaLimit
public import WeakUnits.CoherentNaturality

@[expose] public section

/-! # Restriction of coherent maps along any functor and the derived density criterion -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

open Pasting (functions)
open Pasting.Functions (change)
variable {L : Space V} {s t u : D.Obj} {l : Nat}

def via (F : Index V W) (x : C.Obj) : Ordinary.Fun (Slice.cat F x) (OverId W x) where
  obj p := ⟨F.obj p.src,p.arrow,p.pos⟩
  map f := ⟨F.map f.leg,F.keep f.mem,f.comm⟩
  one _ := Slice.To.ext (F.ident _)
  mul _ _ := Slice.To.ext (F.comp _ _)

def reduce (F : Index V W) (Q : Space W) : Mor (replace Q) (extend F (Q.pull F)) where
  val x := (value (identical W) Q x).restrict (via F x)
  natural _ _ _ := rfl

theorem through_id (F : Index V W) (Q : Space W) : (eta Q).seq (reduce F Q) = unit F Q := rfl

def res (F : Index V W) (P Q : Space W) : Map (derived P Q) (derived (P.pull F) (Q.pull F)) :=
  ((backward (identical W) P Q).thenMap ((reduce F Q).out P)).thenMap
    (forward F P (Q.pull F))

theorem after_inclusion (F : Index V W) (P Q : Space W) :
    (asDerived P Q).thenMap (res F P Q) = coherent F P Q :=
  Pasting.Map.ext fun f =>
    congrArg (fun g => (forward F P (Q.pull F)).app ((reduce F Q).out P |>.app g))
      (write_read (f.seq (unit (identical W) Q)))

theorem res_equiv (F : Index V W) (P : Space W) (d : Mor.Weak (unit F Q))
    (k : ∀ x, Pasting.KanObject (Q.obj x)) : Pasting.HEquiv (res F P Q) := by
  have r : Mor.Weak (reduce F Q) := fun x => Pasting.HEquiv.cancel_left (unit_id Q x) (d x)
  have a : Pasting.HEquiv (backward (identical W) P Q) :=
    ⟨forward (identical W) P Q,.of_eq (Pasting.Map.ext read_write),.of_eq (Pasting.Map.ext write_read)⟩
  exact (a.comp (Mor.out_equiv r (replaced k) (fibrant _ fun s => k (F.obj s)) P)).comp
    (.of_iso (adjunction _ _ _))

theorem eta_mono (Q : Space W) : (eta Q).Monic := by
  intro x n a b h
  have l (a : (Q.obj x).obj n) : (atId Q x).app ((eta Q).val x |>.app a) = a :=
    (Q.ident _).trans ((Q.obj x).ident a)
  exact (l _).symm.trans ((congrArg (atId Q x).app h).trans (l _))


end Ran
end Positive
end WeakUnits.Theta
