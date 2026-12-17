module
public import WeakUnits.FamilyLaws

@[expose] public section

/-! # Transporting all same-dimensional products to selected cells -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}

structure Choice (L : Layer S) where
  X : B → Type
  val : ∀ b, X b → L.X b
  one : ∀ b, Function.Injective (val b)
  closed : ∀ {i a b c} (p : S.P i a b c) (x : X a) (y : X b),
    ∃ z : X c, val c z = L.op p (val a x) (val b y)

namespace Choice
variable {L : Layer S} (Q : Choice L)

noncomputable def mul : Ops Q.X S.P := fun p x y => (Q.closed p x y).choose
theorem value (p : S.P i a b c) (x y) :
    Q.val c (Q.mul p x y) = L.op p (Q.val a x) (Q.val b y) :=
  (Q.closed p x y).choose_spec

theorem strict : Strict (Y := Q.X) (P := S.P) Q.mul := by
  constructor
  · intro i a b c d e f p q r s x y z
    apply Q.one f
    rw [Q.value,Q.value,Q.value,Q.value]
    exact L.laws.1 p q r s _ _ _
  intro i j a b c d e f g h k t p q r s u v x y z w
  apply Q.one k
  rw [Q.value,Q.value,Q.value,Q.value,Q.value,Q.value]
  exact L.laws.2 t p q r s u v _ _ _ _

noncomputable def layer : Layer S := ⟨Q.X,Q.mul,Q.strict⟩

noncomputable def face : FaceMap Q.layer.next L.next where
  map p := ⟨p.wall,Q.val p.wall p.src,Q.val p.wall p.tgt⟩
  joint := by
    intro i a b c h
    cases h with
    | top h => exact .top h _ _ _
    | low p x y z w =>
      have k := Q.value p x z
      have l := Q.value p y w
      dsimp only [layer]
      rw [k,l]
      exact .low p _ _ _ _

inductive Generated (atom : ∀ b, L.X b → Prop) : ∀ b, L.X b → Prop where
  | atom {a : B} {x : L.X a} : atom a x → Generated atom a x
  | mul {i : Fin 4} {a b c : B} (p : S.P i a b c) {x : L.X a} {y : L.X b} :
      Generated atom a x → Generated atom b y → Generated atom c (L.op p x y)

def generated (atom : ∀ b, L.X b → Prop) : Choice L where
  X b := {x : L.X b // Generated atom b x}
  val _ := Subtype.val
  one _ := fun _ _ e => Subtype.ext e
  closed p x y := ⟨⟨_,.mul p x.property y.property⟩,rfl⟩

end Choice

namespace Family

def pull {T : Type} {R : Signature T d} (F : Family S n) (f : FaceMap R S) :
    Family R n where
  nerve a := F.nerve (f.map a)
  strict _ := F.strict _
  act p := F.act (f.joint p)
  laws x := (f.pull (F.level x)).laws
  natural g := fun p => F.natural g (f.joint p)

noncomputable def after (F : Family S (n+1)) (Q : Choice F.vertices) :
    Family Q.layer.next n := F.next.pull Q.face

end Family
end WeakUnits.Cells
