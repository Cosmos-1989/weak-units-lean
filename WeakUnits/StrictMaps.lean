module
public import WeakUnits.Truncation

@[expose] public section

/-!
# Strict functors over varying lower skeleta

Boundary maps are constructed recursively. Preservation of the products
in a lower layer is exactly what is needed to map the matching
rectangles in the next layer. The strict maps here do not yet impose
any condition on units.
-/
namespace WeakUnits.Cells
universe u

variable {B C E : Type u} {d directions : Nat} {S : Signature B d directions}
    {T : Signature C d directions} {U : Signature E d directions}

def FaceMap.seq (f : FaceMap S T) (g : FaceMap T U) : FaceMap S U :=
  ⟨fun x => g.map (f.map x),fun h => g.joint (f.joint h)⟩

/-- Product preserving map in a single dimension. -/
structure Step (f : FaceMap S T) (X : Layer S) (Y : Layer T) where
  val : ∀ a, X.X a → Y.X (f.map a)
  mult : Preserves X (f.pull Y) val

namespace Step
variable {f : FaceMap S T} {g : FaceMap T U} {X : Layer S} {Y : Layer T} {Z : Layer U}

def next (p : Step f X Y) : FaceMap X.next Y.next where
  map a := ⟨f.map a.wall,p.val _ a.src,p.val _ a.tgt⟩
  joint := by
    intro i a b c h
    cases h with
    | low r x y z w =>
      have e := p.mult r x z
      have e' := p.mult r y w
      dsimp only at e e' ⊢
      rw [e,e']
      exact .low (f.joint r) _ _ _ _
    | top hi => exact .top hi _ _ _

def ident (X : Layer S) : Step (FaceMap.ident S) X X := ⟨fun _ => id,fun _ _ _ => rfl⟩

def seq (p : Step f X Y) (q : Step g Y Z) : Step (f.seq g) X Z where
  val a x := q.val _ (p.val a x)
  mult := by
    intro i a b c r x y
    exact (congrArg (q.val _) (p.mult r x y)).trans (q.mult (f.joint r) _ _)

theorem ext {p q : Step f X Y} (h : ∀ a x, p.val a x = q.val a x) : p = q := by
  cases p
  cases q
  dsimp only at h
  cases funext fun a => funext (h a)
  rfl

end Step

def FaceMap.Cover.toStep {f : FaceMap S T} {Y : Layer T} (p : f.Cover Y) :
    Step f p.src Y := ⟨p.val,p.mult⟩

def onObjects (f : B → C) : Step (FaceMap.ident initial) (objects B) (objects C) :=
  ⟨fun _ => f,fun h => False.elim h⟩

structure StrictMap (A B : Four) where
  obj : A.O → B.O
  one : Step (onObjects obj).next A.one B.one
  two : Step one.next A.two B.two
  three : Step two.next A.three B.three
  four : Step three.next A.four B.four

namespace StrictMap
variable {A B C : Four.{u}}

def ident (A : Four) : StrictMap A A :=
  ⟨id,Step.ident _,Step.ident _,Step.ident _,Step.ident _⟩

def seq (p : StrictMap A B) (q : StrictMap B C) : StrictMap A C :=
  ⟨fun x => q.obj (p.obj x),p.one.seq q.one,p.two.seq q.two,
   p.three.seq q.three,p.four.seq q.four⟩

def projection (P : Resolution A) : StrictMap P.source A :=
  ⟨id,P.p.toStep,P.q.toStep,P.r.toStep,P.t.toStep⟩

def category : Ordinary.Category where
  Obj := Four.{u}
  Hom := StrictMap
  one := ident
  mul := seq
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

end StrictMap
end WeakUnits.Cells
