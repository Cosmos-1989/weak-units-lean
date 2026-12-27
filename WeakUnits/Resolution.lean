module
public import WeakUnits.Cells

@[expose] public section

/-!
# Free lower layers with prescribed top fibres

A strict target admits a resolution with a freely generated nonunital
skeleton in degrees 1, 2 and 3. Every parallel boundary in the resolution
has a lift of each prescribed label. In degree 4 the lift is unique.
The top layer may also be obtained from the small Segal diagrams of §6.

The freeness proved here is for operations without identities or mixed
whiskering. This lemma does not identify that free object with a subobject
of a free unital computad or construct a coherent labelling in an arbitrary
complete Segal space.
-/
namespace WeakUnits.Cells
open WeakUnits.Fibres

universe u
variable {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}

/-- A map on boundaries preserving their products in every direction. -/
structure FaceMap (S : Signature B d directions) (T : Signature C d directions) where
  map : B → C
  joint : ∀ {i a b c}, S.P i a b c → T.P i (map a) (map b) (map c)

namespace FaceMap
variable (f : FaceMap S T)

def ident (S : Signature B d directions) : FaceMap S S := ⟨id, fun h => h⟩

def pull (Y : Layer T) : Layer S where
  X a := Y.X (f.map a)
  op p := Y.op (f.joint p)
  laws := by
    constructor
    · intro _ _ _ _ _ _ _ p q r s
      exact Y.laws.1 (f.joint p) (f.joint q) (f.joint r) (f.joint s)
    · intro _ _ _ _ _ _ _ _ _ _ _ ij p q r s t u
      exact Y.laws.2 ij (f.joint p) (f.joint q) (f.joint r)
        (f.joint s) (f.joint t) (f.joint u)

/-- A lift over the boundary map, surjective separately at each
prescribed boundary. -/
structure Cover (Y : Layer T) where
  src : Layer S
  val : ∀ a, src.X a → Y.X (f.map a)
  mult : Preserves src (f.pull Y) val
  onto : ∀ a, Function.Surjective (val a)

variable {f} {Y : Layer T}

def Cover.next (p : f.Cover Y) : FaceMap p.src.next Y.next where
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

variable (f) (Y)

/-- Generate a symbol at a for every target label over f(a). -/
def generate : f.Cover Y where
  src := free S (f.pull Y).X
  val := extension (f.pull Y) (fun _ => id)
  mult := (free_extension (f.pull Y) (fun _ => id)).1
  onto := coverage (f.pull Y) (fun _ => id) (fun _ x => ⟨x,rfl⟩)

def symbol (a) (x : Y.X (f.map a)) : (f.generate Y).src.X a :=
  includeGen S (G := (f.pull Y).X) x

theorem value (a) (x : Y.X (f.map a)) : (f.generate Y).val a (f.symbol Y a x) = x := rfl

/-- Merely pull back in the last dimension. -/
def finish : f.Cover Y where
  src := f.pull Y
  val _ := id
  mult _ _ _ := rfl
  onto _ x := ⟨x,rfl⟩

def IsFree (p : f.Cover Y) : Prop :=
  ∃ g : ∀ a, Y.X (f.map a) → p.src.X a, (∀ a x, p.val a (g a x) = x) ∧
    ∀ (Z : Layer S) (l : ∀ a, Y.X (f.map a) → Z.X a),
    ∃ t : ∀ a, p.src.X a → Z.X a, Preserves p.src Z t ∧ (∀ a x, t a (g a x) = l a x) ∧
      ∀ r : ∀ a, p.src.X a → Z.X a, Preserves p.src Z r →
        (∀ a x, r a (g a x) = l a x) → r = t

theorem free_first : f.IsFree Y (f.generate Y) :=
  ⟨f.symbol Y,f.value Y,fun Z l => ⟨extension Z (G := (f.pull Y).X) l,
    free_extension Z (G := (f.pull Y).X) l⟩⟩

end FaceMap

/-- Four actual degrees with the empty boundary underneath the objects.
The higher boundary indices retain all iterated faces. -/
structure Four where
  O : Type u
  one : Layer (objects O).next
  two : Layer one.next
  three : Layer two.next
  four : Layer three.next

def sameObjects (X : Four) := FaceMap.ident (objects X.O).next

/-- The first comparison fixes all objects. Each subsequent one covers
both faces by the preceding map. -/
structure Resolution (X : Four) where
  p : (sameObjects X).Cover X.one
  q : p.next.Cover X.two
  r : q.next.Cover X.three
  t : r.next.Cover X.four
  paths : (sameObjects X).IsFree X.one p
  diagrams : p.next.IsFree X.two q
  replacements : q.next.IsFree X.three r
  faithful : ∀ a, Function.Injective (t.val a)

def Resolution.source {X : Four} (R : Resolution X) : Four :=
  ⟨X.O,R.p.src,R.q.src,R.r.src,R.t.src⟩

/-- A constructive resolution of every strict four-dimensional target.
No weak unit hypothesis is needed for this part. -/
def resolve (X : Four) : Resolution X :=
  let p := (sameObjects X).generate X.one
  let q := p.next.generate X.two
  let r := q.next.generate X.three
  ⟨p,q,r,r.next.finish X.four,(sameObjects X).free_first _,
    p.next.free_first _,q.next.free_first _,fun _ _ _ e => e⟩

theorem resolution_exists (X : Four) : Nonempty (Resolution X) := ⟨resolve X⟩

/-- A strict lower skeleton with possibly nondiscrete labelling spaces
at the top. Take the actual components, with products forced by the
binary faces, before resolving the three lower degrees. -/
theorem from_diagrams (O : Type u) (one : Layer (objects O).next)
    (two : Layer one.next) (three : Layer two.next)
    (U : three.Ends → Segal.Space.{u}) (D : Segal.Data U three.next.P) :
    ∃ m : Ops (fun a => (U a).π) three.next.P,
    ∃ h : Strict (P := three.next.P) (Y := fun a => (U a).π) m,
      (∀ {i a b c} (p : three.next.P i a b c) (z : (D.bin p).lab.V),
        m p ((U a).cls ((D.bin p).left.val z)) ((U b).cls ((D.bin p).right.val z)) =
          (U c).cls ((D.bin p).out.val z)) ∧
      Nonempty (Resolution ⟨O,one,two,three,⟨fun a => (U a).π,m,h⟩⟩) := by
  obtain ⟨m,calcF,h,_⟩ := D.strict
  refine ⟨m,h,?_,resolution_exists _⟩
  intro i a b c p z
  exact calcF p (x := (D.bin p).left.val z) (y := (D.bin p).right.val z)
    (z := (D.bin p).out.val z) ⟨z,rfl,rfl,rfl⟩

end WeakUnits.Cells
