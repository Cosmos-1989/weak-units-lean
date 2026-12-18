module
public import WeakUnits.MarkedTriangle

@[expose] public section

/-! # Filling time horns in the space of equivalences at all vertices -/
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

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

variable {d a b : Nat}

namespace Flow
open Bisimplex (delta)
variable {G H J : SetPre (wreath C)} {X Y Z : Pre delta}

open Bisimplex (row rowMap)
variable {U V : Pasting.Sub (simplex m)} {a : NatMap G H}

namespace Travel
open Repetition (ground)
open Outer (Invertible ob arr)
open Pasting.ComponentsOf (Closed detect)
open Pasting (PartialMap)

open Pasting.Horn (horn includeHorn)

theorem interval_any (K : Simp) (h : i ≤ 1) (p : PartialMap (horn 1 i) K) :
    ∃ z : PartialMap (Pasting.full (simplex 1)) K, z.restr (includeHorn 1 i) = p := by
  let a := Arrow.pick (n := 1) (⟨i,Nat.succ_le_succ h⟩)
  have m : (horn 1 i).has a := ⟨1-i,by omega,by omega,fun _ _ => (by omega : i ≠ 1-i)⟩
  let z := p.val a m
  refine ⟨⟨fun _ _ => K.constant z _,fun u _ _ => (K.constant_natural z u).symm⟩,?_⟩
  apply PartialMap.ext
  intro n u e
  have eq : (Arrow.drop n).comp a = u := by
    obtain ⟨j,b,l,v⟩ := e
    apply Arrow.ext
    intro x hx
    change i = u.atV x hx
    have := u.bound x hx
    have := v x hx
    omega
  exact (p.natural (Arrow.drop n) a m).symm.trans
    (show p.val ((Arrow.drop n).comp a) _ = p.val u e from by cases eq; rfl)

theorem extension_marked (k : SegalFibrant B₀.wreathSystem T) (h : 2 ≤ m) (w : i ≤ m)
    (p : PartialMap (horn m i) (row (core G T) n))
    {y : ((obj G T).obj m).obj n}
    (l : y.restr (top (strip G (horn m i))) = decode (original p)) :
    (permitted G T m).has y := by
  intro g v u
  apply all_edges k h w (((obj G T).obj m).act u y) g _ v
  intro t e
  have z := Label.at_eq l (x := susp C.pt) (G.res ((wreath C).last _) g,t) e
  exact (congrArg (fun b => Invertible (ground T) ((arr T).act u b)) z).mpr
    ((p.val t e).property g (Arrow.ident 1) u)

theorem objects_kan (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) (n : Nat) :
    KanObject (row (core (vertices S) T) n) := by
  apply (Pasting.Horn.object_test _).mpr
  intro m i l h p
  by_cases b : m = 1
  · subst m
    exact interval_any _ h p
  have d : 2 ≤ m := by omega
  let a := repeats S (horn m i)
  have e : ExtendsAt T (strip (vertices S) (horn m i)) (full _)
      (fun z => ∀ j, Transport.admits (timePart (pt C) (horn m i)) T (a.sideLabel z j)) :=
    a.conditional _ (fun _ => Transport.Core.horns k d h) (fun j _ f => f j)
  have g (u : Arrow 0 n) (j) :
      Transport.admits (timePart (pt C) (horn m i)) T
        (a.sideLabel ((Site.space _ T).act u (decode (original p))) j) :=
    fun t v _ => (p.val t.2 v).property j (Arrow.ident 1) u
  obtain ⟨y,r⟩ := choose e.choose_spec (decode (original p)) g
  exact ⟨showAll ⟨y,extension_marked k d h p r⟩,original_injective
    ((congrArg encode r).trans (encode_decode (original p)))⟩

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
