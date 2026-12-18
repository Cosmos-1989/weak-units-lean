module
public import WeakUnits.ObjectCech

@[expose] public section

/-! # Changing the choice of lifts preserves the latching subdiagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Change
open Outer (ob)
open Prism (Sweep Palette)
open Entire (Double)
variable {X Y T : Pre (wreath C)} {V W J : Simp} (q : Map V (ob X))

namespace Labels
variable {q}

def choose (b : Vtx k) (p : Palette S) (t : Labels q S n k) : Labels q S n k where
  val := t.val
  tag i j := t.tag (if p j = 0 then b else i) j
  atTag _ _ := t.atTag _ _

theorem initial (t : Labels q S n k) :
    choose 0 (fun _ => 0) t = along (Arrow.drop k) (along (Arrow.pick 0) t) := rfl

theorem final (t : Labels q S n k) :
    choose 0 (fun _ => 1) t = t := rfl

theorem preserve {t : Labels q S n k} (p : Palette S)
    (h : (Pasting.Skeleta.sk (row q S n) k).has t) :
    (Pasting.Skeleta.sk (row q S n) k).has (choose 0 p t) := by
  obtain ⟨l,v,u,s,rfl⟩ := h
  refine ⟨l,v,u,choose (Ordinal.atVertex u 0) p s,ext rfl ?_⟩
  intro i j
  change s.tag (if p j = 0 then Ordinal.atVertex u 0 else Ordinal.atVertex u i) j =
    s.tag (Ordinal.atVertex u (if p j = 0 then 0 else i)) j
  split <;> rfl

end Labels

abbrev latch (k : Nat) := Entire.diagram ((cech q).latching k).diagram

def repeatFirst (k : Nat) : Transform ((cech q).layer (k+1)) (latch q (k+1)) where
  val _ :=
    { app := fun t => ⟨Labels.choose 0 (fun _ => 0) t,⟨0,Nat.zero_lt_succ _,Arrow.drop _,
        Labels.along (Arrow.pick 0) t,rfl⟩⟩
      natural := fun _ _ => rfl }
  natural _ _ := rfl

def blend (k : Nat) : Sweep ((cech q).layer k) ((cech q).layer k) where
  run _ p := ⟨Labels.choose 0 p,fun _ _ => rfl⟩
  natural _ _ _ := rfl

def blendSub (k : Nat) : Sweep (latch q k) (latch q k) where
  run _ p := ⟨fun t => ⟨_,Labels.preserve p t.property⟩,fun _ _ => rfl⟩
  natural _ _ _ := rfl

theorem contract (a : Repetition.Adequate T) (h : InjectiveFibrant T)
    (v : Sweep.Receives T) (k : Nat) : HEquiv (((cech q).latch (k+1)).into T) :=
  ⟨(repeatFirst q k).into T,(blend q (k+1)).homotopic a h v,
    (blendSub q (k+1)).homotopic a h v⟩

theorem inclusion (a : Repetition.Adequate T) (h : InjectiveFibrant T) (v : Sweep.Receives T) :
    HEquiv ((cech q).includeZero.into T) :=
  (cech q).include_equiv h (contract q a h v)

end Change

end
end Unital

end Positive
end WeakUnits.Theta
