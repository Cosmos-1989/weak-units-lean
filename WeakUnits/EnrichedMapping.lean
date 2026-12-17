module
public import WeakUnits.PositiveSpaces
public import WeakUnits.SimplicialIso

@[expose] public section

/-! # The simplicial enrichment of presheaves and of their positive restrictions -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

def times (K L : Simp) : Simp where
  obj n := K.obj n × L.obj n
  act u t := (K.act u t.1,L.act u t.2)
  ident t := Prod.ext (K.ident t.1) (L.ident t.2)
  comp u v t := Prod.ext (K.comp u v t.1) (L.comp u v t.2)

def Pre.tensor (X : Pre C) (K : Simp) : Pre C where
  obj x := times (X.obj x) K
  act f := ⟨fun t => ((X.act f).app t.1,t.2),fun u t => Prod.ext ((X.act f).natural u t.1) rfl⟩
  ident t := Prod.ext (X.ident t.1) rfl
  comp f g t := Prod.ext (X.comp f g t.1) rfl

def Pre.vary (X : Pre C) (a : Map K L) : Transform (X.tensor K) (X.tensor L) where
  val _ := ⟨fun t => (t.1,a.app t.2),fun u t => Prod.ext rfl (a.natural u t.2)⟩
  natural _ _ := rfl

def Transform.tensor (a : Transform X Y) (K : Simp) : Transform (X.tensor K) (Y.tensor K) where
  val x := ⟨fun t => ((a.val x).app t.1,t.2),fun u t => Prod.ext ((a.val x).natural u t.1) rfl⟩
  natural f t := Prod.ext (a.natural f t.1) rfl

def Pre.maps (X Y : Pre C) : Simp where
  obj n := Transform (X.tensor (Pasting.simplex n)) Y
  act u t := (X.vary (simplexMap u)).thenMap t
  ident _ := rfl
  comp _ _ _ := rfl

def Transform.into (a : Transform X Y) (T : Pre C) : Map (Y.maps T) (X.maps T) :=
  ⟨fun t => (a.tensor _).thenMap t,fun _ _ => rfl⟩

def Transform.out (a : Transform X Y) (T : Pre C) : Map (T.maps X) (T.maps Y) :=
  ⟨fun t => t.thenMap a,fun _ _ => rfl⟩

namespace Positive
variable {W : Wide C} {P Q : Space W}

def Space.tensor (P : Space W) (K : Simp) : Space W where
  obj x := times (P.obj x) K
  act f h := ⟨fun t => ((P.act f h).app t.1,t.2),
    fun u t => Prod.ext ((P.act f h).natural u t.1) rfl⟩
  ident t := Prod.ext (P.ident t.1) rfl
  comp f g h l t := Prod.ext (P.comp f g h l t.1) rfl

def Space.vary (P : Space W) (a : Map K L) : Mor (P.tensor K) (P.tensor L) where
  val _ := ⟨fun t => (t.1,a.app t.2),fun u t => Prod.ext rfl (a.natural u t.2)⟩
  natural _ _ _ := rfl

def Mor.tensor (a : Mor P Q) (K : Simp) : Mor (P.tensor K) (Q.tensor K) where
  val x := ⟨fun t => ((a.val x).app t.1,t.2),fun u t => Prod.ext ((a.val x).natural u t.1) rfl⟩
  natural f h t := Prod.ext (a.natural f h t.1) rfl

def Space.maps (P Q : Space W) : Simp where
  obj n := Mor (P.tensor (Pasting.simplex n)) Q
  act u t := (P.vary (simplexMap u)).seq t
  ident _ := rfl
  comp _ _ _ := rfl

def Mor.into (a : Mor P Q) (R : Space W) : Map (Q.maps R) (P.maps R) :=
  ⟨fun t => (a.tensor _).seq t,fun _ _ => rfl⟩

def restriction (W : Wide C) (X Y : Pre C) :
    Map (X.maps Y) ((restrict W X).maps (restrict W Y)) :=
  ⟨fun f => arrow W f,fun _ _ => rfl⟩

end Positive
end WeakUnits.Theta
