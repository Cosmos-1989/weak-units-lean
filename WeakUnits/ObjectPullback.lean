module
public import WeakUnits.ObjectTracks

@[expose] public section

/-! # Strict pullback on objects computes pullback along the mapping path fibration -/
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

open Pasting.MappingPath (last shorten sectionMap factored shorten_start shorten_end)
open Repetition (ground)
open Pasting.Cylinder (const)
open Pasting.Track (slab plug)

variable {q} {a : Map (slab (Base q S)) (X.obj S)} (h : anchored q S a)
open Pasting.Over.Fields (Record)

theorem end_eq (h : anchored q S a) (x : (Base q S).obj n) (t : Arrow n 1)
    (i : Vtx 0) (j : Vtx S.len) :
    (last q).app (shorten (f := q) (x.tag i j) t) = (atV X S j).app (a.app (x,t)) := by
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact congrArg (fun z => Record.item z j) (h.2.2 x t).symm

def retr (h : anchored q S a) : Map (Base q S) ((obj q).obj S) where
  app x :=
    { val := a.app (x,const 0 _)
      tag i j := (x.tag i j).source
      atTag i j :=
        (congrArg (fun g => Map.app g (x.tag i j).source) (factored q).symm).trans
          ((congrArg (last q).app (shorten_start (f := q) (x.tag i j)).symm).trans
            (end_eq h x _ _ _)) }
  natural u x := Labels.ext (a.natural u (x,const 0 _)) fun _ _ => rfl

def contractPath (h : anchored q S a) : Homotopy ((retr h).thenMap ((insert q).val S))
    (Pasting.identity (Base q S)) where
  run x t := ⟨a.app (x,t),fun i j => shorten (f := q) (x.tag i j) t,end_eq h x t⟩
  natural u x t := Labels.ext (a.natural u (x,t)) fun _ _ => rfl
  start x := Labels.ext rfl fun i j => shorten_start (f := q) (x.tag i j)
  finish x := Labels.ext (h.1 x) fun i j => shorten_end (f := q) (x.tag i j)

theorem change_equiv (q : Map V (ob X)) (k : KanFibration (vertices X S)) :
    HEquiv ((insert q).val S) := by
  obtain ⟨a,r⟩ := lifting q k
  exact ⟨retr r,.of_eq (Pasting.Map.ext fun x => Labels.ext (r.2.1 x (const 0 _))
    fun _ _ => rfl),.step (contractPath r)⟩

theorem change_on_maps (q : Map V (ob X)) {R : Support C} (h : SegalFibrant R.wreathSystem X)
    (v : InjectiveFibrant T) : HEquiv ((insert q).into T) :=
  Entire.into_equiv (f := insert q) (fun S => change_equiv q (vertices_kan h S)) v

end Change

end
end Unital

end Positive
end WeakUnits.Theta
