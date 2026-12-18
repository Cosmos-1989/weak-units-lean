module
public import WeakUnits.EnrichedMapping

@[expose] public section

/-! # Binary products of presheaves and of their positive restrictions -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

def Pre.prod (X Y : Pre C) : Pre C where
  obj x := times (X.obj x) (Y.obj x)
  act f := ⟨fun t => ((X.act f).app t.1,(Y.act f).app t.2),
    fun u t => Prod.ext ((X.act f).natural u t.1) ((Y.act f).natural u t.2)⟩
  ident t := Prod.ext (X.ident t.1) (Y.ident t.2)
  comp u v t := Prod.ext (X.comp u v t.1) (Y.comp u v t.2)

def Pre.fst (X Y : Pre C) : Transform (X.prod Y) X :=
  ⟨fun _ => ⟨Prod.fst,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def Pre.snd (X Y : Pre C) : Transform (X.prod Y) Y :=
  ⟨fun _ => ⟨Prod.snd,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def Transform.pair (f : Transform Z X) (g : Transform Z Y) : Transform Z (X.prod Y) where
  val _ := ⟨fun t => ((f.val _).app t,(g.val _).app t),
    fun u t => Prod.ext ((f.val _).natural u t) ((g.val _).natural u t)⟩
  natural a t := Prod.ext (f.natural a t) (g.natural a t)

namespace Positive
variable {W : Wide C} {P Q R : Space W}

def Space.prod (P Q : Space W) : Space W where
  obj x := times (P.obj x) (Q.obj x)
  act f h := ⟨fun t => ((P.act f h).app t.1,(Q.act f h).app t.2),
    fun u t => Prod.ext ((P.act f h).natural u t.1) ((Q.act f h).natural u t.2)⟩
  ident t := Prod.ext (P.ident t.1) (Q.ident t.2)
  comp u v h k t := Prod.ext (P.comp u v h k t.1) (Q.comp u v h k t.2)

def Space.fst (P Q : Space W) : Mor (P.prod Q) P :=
  ⟨fun _ => ⟨Prod.fst,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩

def Space.snd (P Q : Space W) : Mor (P.prod Q) Q :=
  ⟨fun _ => ⟨Prod.snd,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩

def Mor.pair (f : Mor R P) (g : Mor R Q) : Mor R (P.prod Q) where
  val _ := ⟨fun t => ((f.val _).app t,(g.val _).app t),
    fun u t => Prod.ext ((f.val _).natural u t) ((g.val _).natural u t)⟩
  natural a h t := Prod.ext (f.natural a h t) (g.natural a h t)

def Mor.prod {S : Space W} (f : Mor P R) (g : Mor Q S) : Mor (P.prod Q) (R.prod S) :=
  ((P.fst Q).seq f).pair ((P.snd Q).seq g)

theorem restriction_prod (W : Wide C) (X Y : Pre C) :
    restrict W (X.prod Y) = (restrict W X).prod (restrict W Y) := rfl

end Positive
end WeakUnits.Theta
