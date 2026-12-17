module
public import WeakUnits.NerveInterval

@[expose] public section

/-! # Universal arrows, reflectors and the two natural transformations on the indexing nerves -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

def fullCat (J : Category.{0,0}) (P : J.Obj → Prop) : Category.{0,0} where
  Obj := {x : J.Obj // P x}
  Hom x y := J.Hom x.val y.val
  one x := J.one x.val
  mul := J.mul
  left := J.left
  right := J.right
  assoc := J.assoc

def forget (J : Category.{0,0}) (P : J.Obj → Prop) : Fun (fullCat J P) J :=
  ⟨fun x => x.val,fun f => f,fun _ => rfl,fun _ _ => rfl⟩

structure Reflect (J : Category.{0,0}) (P : J.Obj → Prop) where
  dest : J.Obj → J.Obj
  member : ∀ a, P (dest a)
  unit : ∀ a, J.Hom a (dest a)
  initial : ∀ {a b}, P b → ∀ f : J.Hom a b,
    ∃ g : J.Hom (dest a) b, J.mul (unit a) g = f ∧
      ∀ h, J.mul (unit a) h = f → h = g

namespace Reflect
variable {P : J.Obj → Prop} (R : Reflect J P) {a b c : J.Obj}

theorem cancel (h : P b) {f g : J.Hom (R.dest a) b}
    (e : J.mul (R.unit a) f = J.mul (R.unit a) g) : f = g :=
  ((R.initial h (J.mul (R.unit a) g)).choose_spec.2 f e).trans
    ((R.initial h _).choose_spec.2 g rfl).symm

noncomputable def along (f : J.Hom a b) : J.Hom (R.dest a) (R.dest b) :=
  (R.initial (R.member b) (J.mul f (R.unit b))).choose

theorem triangle (f : J.Hom a b) : J.mul (R.unit a) (R.along f) = J.mul f (R.unit b) :=
  (R.initial (R.member b) _).choose_spec.1

noncomputable def reflector : Fun J (fullCat J P) where
  obj a := ⟨_,R.member a⟩
  map := R.along
  one a := by
    apply R.cancel (R.member a)
    exact (R.triangle (J.one a)).trans ((J.left _).trans (J.right _).symm)
  mul := by
    intro a b c f g
    apply R.cancel (R.member c)
    change _ = J.mul (R.unit a) (J.mul (R.along f) (R.along g))
    rw [R.triangle,← J.assoc,R.triangle,J.assoc,J.assoc,R.triangle]

noncomputable def compare : Change (ident J) (seq R.reflector (forget J P)) :=
  ⟨R.unit,fun f => (R.triangle f).symm⟩

noncomputable def compareAt : Change (ident (fullCat J P)) (seq (forget J P) R.reflector) :=
  ⟨fun a => R.unit a.val,fun f => (R.triangle f).symm⟩

noncomputable def counit (b : (fullCat J P).Obj) : J.Hom (R.dest b.val) b.val :=
  (R.initial b.property (J.one b.val)).choose

theorem inverse (b : (fullCat J P).Obj) : J.mul (R.unit b.val) (R.counit b) = J.one b.val ∧
    J.mul (R.counit b) (R.unit b.val) = J.one (R.dest b.val) := by
  have e : J.mul (R.unit b.val) (R.counit b) = J.one b.val := (R.initial b.property _).choose_spec.1
  refine ⟨e,R.cancel (R.member b.val) ?_⟩
  rw [← J.assoc,e,J.left,J.right]

end Reflect
end WeakUnits.Bar
