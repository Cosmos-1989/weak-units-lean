module
public import WeakUnits.DiagramBox

@[expose] public section

/-! # Simplicial parameters and the enriched injective lifting criterion on wide subcategories -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Parameter
open Pasting (PartialMap Sub)
variable {U E : Sub K}

def decode (a : PartialMap U (P.maps Q)) : Mor (P.tensor U.toSimp) Q where
  val x := ⟨fun t => ((a.val t.2.val t.2.property).val x).app (t.1,Arrow.ident _),by
    intro m n u t
    exact (congrArg (fun z : (P.maps Q).obj m => (z.val x).app (m := m)
      ((P.obj x).act u t.1,Arrow.ident m)) (a.natural u t.2.val t.2.property)).trans
        (((a.val t.2.val t.2.property).val x).natural u (t.1,Arrow.ident n))⟩
  natural f w t := (a.val t.2.val t.2.property).natural f w (t.1,Arrow.ident _)

def encode (p : Mor (P.tensor U.toSimp) Q) : PartialMap U (P.maps Q) where
  val t h := (P.vary (Tensor.element t h)).seq p
  natural u t _ := Mor.ext fun x m a => congrArg (fun z => (p.val x).app (m := m) (a.1,z))
    (Subtype.ext (K.comp a.2 u t))

theorem decode_encode (p : Mor (P.tensor U.toSimp) Q) : decode (encode p) = p :=
  Mor.ext fun x n t => congrArg (fun z => (p.val x).app (m := n) (t.1,z)) (Subtype.ext (K.ident t.2.val))

theorem encode_decode (a : PartialMap U (P.maps Q)) : encode (decode a) = a :=
  PartialMap.ext fun t h => Mor.ext fun x m z =>
    congrArg (fun p : (P.maps Q).obj m => (p.val x).app (m := m) (z.1,Arrow.ident m)) (a.natural z.2 t h)

theorem inject {a b : PartialMap U (P.maps Q)} (e : decode a = decode b) : a = b :=
  (encode_decode _).symm.trans ((congrArg encode e).trans (encode_decode _))

theorem lift (r : Fibrant R) {a : Mor P Q} (h : a.Monic)
    (u : Pasting.Below U E) (d : (Box.domain a u.embed).embed.Local) :
    Pasting.Lifts (a.into R) u := by
  intro s t e
  have j : Box.Matches a u.embed (decode t) (decode s) := fun x {n} z v =>
    congrArg (fun w => ((decode w).val x).app (m := n) (z,v)) e.symm
  obtain ⟨q,l,m⟩ := Box.extend h u.one j r d
  exact ⟨encode q,inject ((congrArg (fun b => (Q.vary u.embed).seq b) (decode_encode q)).trans m),
    inject ((congrArg (fun b => (a.tensor _).seq b) (decode_encode q)).trans l)⟩

end Parameter

theorem Fibrant.strong (r : Fibrant R) : Strong R :=
  by
    intro P Q a m h K U E u
    exact Parameter.lift r m u (Box.local_left a _ h)

theorem Fibrant.maps_kan (r : Fibrant R) {a : Mor P Q} (h : a.Monic) : KanFibration (a.into R) :=
  fun u k => Parameter.lift r h u (Box.local_right a _ (u.vertical k))

end Positive
end WeakUnits.Theta
