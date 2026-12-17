module
public import WeakUnits.ThetaKan

@[expose] public section

/-!
# Lifting on the site of shapes

A horizontal object is an ordinary set-valued presheaf. Maps into a
simplicial presheaf T with a chosen vertical parameter V are ordinary
maps to its power by V. This includes nonconstant parameters and all
reindexings. The lifting test quantifies over vertical subobjects.
-/
namespace WeakUnits.Theta.Site

structure SetPre (C : Cat) where
  obj : C.Obj → Type
  res : ∀ {x y}, C.hom x y → obj y → obj x
  ident : ∀ {x} (t : obj x), res (C.unit x) t = t
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z) (t : obj z),
    res f (res g t) = res (C.mul f g) t

variable {C : Cat} {X Y K L : SetPre C}

/-- Yoneda presheaf at a shape. -/
def yo {C : Cat} (x : C.Obj) : SetPre C where
  obj y := C.hom y x
  res := C.mul
  ident := C.left
  comp f g t := (C.assoc f g t).symm

structure NatMap (X Y : SetPre C) where
  app : ∀ {x}, X.obj x → Y.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y), app (X.res f s) = Y.res f (app s)

def NatMap.seq (p : NatMap X K) (q : NatMap K L) : NatMap X L where
  app x := q.app (p.app x)
  natural f x := by rw [p.natural,q.natural]

structure Part (X : SetPre C) where
  has : ∀ {x}, X.obj x → Prop
  stable : ∀ {x y} (f : C.hom x y) {s : X.obj y}, has s → has (X.res f s)

def full (X : SetPre C) : Part X := ⟨fun _ => True, fun _ _ _ => trivial⟩

def Below (A B : Part X) : Prop := ∀ {x} (s : X.obj x), A.has s → B.has s

variable {A B D : Part X}

theorem Below.trans (h : Below A B) (k : Below B D) : Below A D := fun x hx => k x (h x hx)
theorem top (A : Part X) : Below A (full X) := fun _ _ => trivial

theorem Part.ext {A B : Part X} (h : ∀ {x} (s : X.obj x), A.has s ↔ B.has s) : A = B := by
  cases A
  cases B
  dsimp only at h
  cases funext fun x => funext fun s => propext (@h x s)
  rfl

structure Label (A : Part X) (K : SetPre C) where
  val : ∀ {x} (s : X.obj x), A.has s → K.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y) (h : A.has s),
    val (X.res f s) (A.stable f h) = K.res f (val s h)

namespace Label

def post (a : Label A K) (p : NatMap K L) : Label A L where
  val x h := p.app (a.val x h)
  natural f x h := by rw [a.natural,p.natural]

def restr (b : Label B K) (h : Below A B) : Label A K where
  val x e := b.val x (h x e)
  natural f x e := b.natural f _ (h x e)

theorem ext {a b : Label A K} (e : ∀ {x} (s : X.obj x) h, a.val s h = b.val s h) : a = b := by
  cases a
  cases b
  dsimp only at e
  cases funext fun x => funext fun s => funext (@e x s)
  rfl

theorem at_eq {a b : Label A K} (e : a = b) {x} (s : X.obj x) h :
    a.val s h = b.val s h := congrArg (fun t => t.val s h) e

theorem congr (a : Label A K) {x} {s t : X.obj x} (hs : A.has s) (ht : A.has t)
    (e : s = t) : a.val s hs = a.val t ht := by cases e; rfl

end Label

/-- Restricting on the horizontal side gives the diagonal filler condition. -/
def Lifts (p : NatMap K L) (h : Below A B) : Prop :=
  ∀ (a : Label A K) (b : Label B L), a.post p = b.restr h →
    ∃ s : Label B K, s.restr h = a ∧ s.post p = b

variable {Y₀ : Pasting.Simp} {U V : Pasting.Sub Y₀}

def power (T : Pre C) (V : Pasting.Sub Y₀) : SetPre C where
  obj x := Pasting.PartialMap V (T.obj x)
  res f s := s.post (T.act f)
  ident _ := Pasting.PartialMap.ext fun _ _ => T.ident _
  comp f g _ := Pasting.PartialMap.ext fun _ _ => T.comp f g _

def test (T : Pre C) (u : Pasting.Below U V) : NatMap (power T V) (power T U) where
  app s := Pasting.PartialMap.restr s u
  natural _ _ := rfl

def Exact (T : Pre C) (A B : Part X) : Prop :=
  ∃ h : Below A B, ∀ {Y : Pasting.Simp} {U V : Pasting.Sub Y} (u : Pasting.Below U V),
    Lifts (test T u) h

end WeakUnits.Theta.Site
