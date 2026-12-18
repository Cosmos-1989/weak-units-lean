module
public import WeakUnits.EndEvaluation

@[expose] public section

/-! # Full subcategories of the positive site and the base change of comma categories -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

structure Subsite (W : Wide C) where
  mem : C.Obj → Prop
  pt : mem C.pt

namespace Subsite
variable (S : Subsite W)

def cat : Cat where
  Obj := {x : C.Obj // S.mem x}
  hom a b := C.hom a.val b.val
  unit x := C.unit x.val
  mul := C.mul
  left := C.left
  right := C.right
  assoc := C.assoc
  pt := ⟨_,S.pt⟩
  last x := C.last x.val
  unique := C.unique

def arrows : Wide S.cat where
  has f := W.has f
  unit x := W.unit x.val
  comp := W.comp

def root : Index S.arrows W where
  obj a := a.val
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep h := h

def narrow (F : Index V W) (h : ∀ a, S.mem (F.obj a)) : Index V S.arrows where
  obj a := ⟨_,h a⟩
  map f := F.map f
  ident := F.ident
  comp := F.comp
  keep u := F.keep u

variable (F : Index V W) (h : ∀ a, S.mem (F.obj a)) (x : S.cat.Obj)

def embed : Ordinary.Fun (Slice.cat (S.narrow F h) x) (Slice.cat F x.val) where
  obj a := ⟨a.src,a.arrow,a.pos⟩
  map f := ⟨f.leg,f.mem,f.comm⟩
  one _ := rfl
  mul _ _ := rfl

def lift : Ordinary.Fun (Slice.cat F x.val) (Slice.cat (S.narrow F h) x) where
  obj a := ⟨a.src,a.arrow,a.pos⟩
  map f := ⟨f.leg,f.mem,f.comm⟩
  one _ := rfl
  mul _ _ := rfl

def baseChange (T : Space V) :
    Pasting.SimpIso ((Ran.extend F T).obj x.val) ((Ran.extend (S.narrow F h) T).obj x) :=
  ⟨(Ran.value F T x.val).restrict (S.embed F h x),
    (Ran.value (S.narrow F h) T x).restrict (S.lift F h x),fun _ => rfl,fun _ => rfl⟩

theorem restrict_dense (d : ∀ a, S.mem a → HEquiv ((Ran.unit F P).val a)) :
    Mor.Weak (Ran.unit (S.narrow F h) (P.pull S.root)) :=
  fun t => (d _ t.property).comp (.of_iso (S.baseChange F h t (P.pull F)))

end Subsite

end Positive
end WeakUnits.Theta
