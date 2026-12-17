module
public import WeakUnits.IntervalTransport

@[expose] public section

/-! # Intervals containing a vertex retract to the category of inner parameters -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

def params (V : Wide D) : Ordinary.Category.{0,0} where
  Obj := D.Obj
  Hom x y := {f : D.hom x y // V.has f}
  one x := ⟨_,V.unit x⟩
  mul f g := ⟨_,V.comp f.property g.property⟩
  left f := Subtype.ext (D.left f.val)
  right f := Subtype.ext (D.right f.val)
  assoc f g h := Subtype.ext (D.assoc f.val g.val h.val)

abbrev AtVertex (F : Index V W) {S : Shape C} (i : Fin (S.len+1)) :=
  Bar.fullCat (Intervals F S) (contains i)

def zeroChart (S : Shape C) (i : Fin (S.len+1)) (x : C.Obj) : Hom (block 0 x) S :=
  ⟨Arrow.pick i,fun j => Fin.elim0 j⟩

theorem zero_equal {x : C.Obj} {f g : Hom (block 0 x) S}
    (h : f.outer.first = g.outer.first) : f = g := by
  refine Hom.ext (Arrow.ext ?_) (fun j => Fin.elim0 j)
  intro k w
  obtain rfl := Nat.eq_zero_of_le_zero w
  exact h

def vertexChart (F : Index V W) {S : Shape C} (i : Fin (S.len+1)) (t : D.Obj) :
    (AtVertex F (S := S) i).Obj :=
  ⟨⟨⟨(0,t),zeroChart S i (F.obj t),
    ⟨Increasing.of_hits (fun k => Fin.elim0 k),fun k => Fin.elim0 k⟩⟩,
    fun k h => by obtain rfl := Nat.eq_zero_of_le_zero h; rfl⟩,⟨0,rfl⟩⟩

def forgetVertex (F : Index V W) {S : Shape C} (i : Fin (S.len+1)) :
    Ordinary.Fun (AtVertex F (S := S) i) (params V) where
  obj a := a.val.val.src.2
  map g := ⟨g.leg.2,g.mem.2⟩
  one _ := rfl
  mul _ _ := rfl

def putVertex (F : Index V W) {S : Shape C} (i : Fin (S.len+1)) :
    Ordinary.Fun (params V) (AtVertex F (S := S) i) where
  obj := vertexChart F i
  map g := ⟨(Arrow.ident 0,g.val),⟨Increasing.ident _,g.property⟩,zero_equal rfl⟩
  one _ := Slice.To.ext rfl
  mul _ _ := Slice.To.ext rfl

def vertexLeg (h : contains i a) : Arrow 0 a.val.src.1 :=
  Arrow.pick (loc h)

theorem vertexInc (h : contains i a) : Increasing (vertexLeg h) :=
  Increasing.of_hits (fun k => Fin.elim0 k)

def anchor (F : Index V W) {S : Shape C} (i : Fin (S.len+1)) :
    Bar.Change (Bar.seq (forgetVertex F (S := S) i) (putVertex F i)) (Bar.ident _) where
  val a := ⟨(vertexLeg a.property,D.unit _),⟨vertexInc _,V.unit _⟩,
    zero_equal (congrArg Fin.val (lookup a.property))⟩
  natural := by
    intro a b g
    apply Slice.To.ext
    apply Prod.ext
    · apply Arrow.ext
      intro k h
      obtain rfl := Nat.eq_zero_of_le_zero h
      exact congrArg Fin.val (next_loc (a := a.val) (b := b.val) g a.property).symm
    exact (D.right g.leg.2).trans (D.left _).symm

end
end Rect
end Positive
end WeakUnits.Theta
