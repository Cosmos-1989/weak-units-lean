module
public import WeakUnits.Theta

@[expose] public section

/-!
# Truncation and inclusion of shapes

Applying a functor in each slot of a wreath shape preserves composition.
A natural bijection between hom sets passes to wreath categories by
leaving the outer arrow fixed. Starting with the terminal category gives
the adjunction collapsing the highest cells, including Θ₄ to Θ₃ of §6.
-/
namespace WeakUnits.Theta
open WeakUnits.Pasting

structure Fun (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y}, C.hom x y → D.hom (obj x) (obj y)
  ident : ∀ x, map (C.unit x) = D.unit (obj x)
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z), map (C.mul f g) = D.mul (map f) (map g)

variable {C D : Cat}

namespace Fun
variable (F : Fun C D) {X Y Z : Shape C}

def onShape (X : Shape C) : Shape D := ⟨X.len,fun i => F.obj (X.slot i)⟩

def onHom (f : Hom X Y) : Hom (F.onShape X) (F.onShape Y) :=
  ⟨f.outer, fun i j h => F.map (f.inner i j h)⟩

theorem on_unit (X : Shape C) : F.onHom (unit X) = unit (F.onShape X) := by
  refine Hom.ext rfl ?_
  intro i j a b
  obtain rfl := cross_id (i := i) (j := j) a
  exact F.ident _

theorem on_mul (f : Hom X Y) (g : Hom Y Z) :
    F.onHom (mul f g) = mul (F.onHom f) (F.onHom g) := by
  refine Hom.ext rfl ?_
  intro i k h h'
  obtain ⟨j,a,b⟩ := split_cross (f := f.outer) (g := g.outer) h
  exact (congrArg (fun t => F.map t) (component f g i j k a b h)).trans
    ((F.comp _ _).trans (component (F.onHom f) (F.onHom g) i j k a b h').symm)

noncomputable def slots : Fun (wreath C) (wreath D) where
  obj := F.onShape
  map := F.onHom
  ident := F.on_unit
  comp := F.on_mul

end Fun

/-- Collapse to the preceding dimension is left adjoint to the
inclusion of lower shapes. The hom bijection is natural in both variables. -/
structure Reduction (C D : Cat) where
  r : Fun C D
  i : Fun D C
  toLower : ∀ {x y}, C.hom x (i.obj y) → D.hom (r.obj x) y
  toHigher : ∀ {x y}, D.hom (r.obj x) y → C.hom x (i.obj y)
  lower : ∀ {x y} (f : D.hom (r.obj x) y), toLower (toHigher f) = f
  higher : ∀ {x y} (f : C.hom x (i.obj y)), toHigher (toLower f) = f
  source : ∀ {x y z} (a : C.hom x y) (b : C.hom y (i.obj z)),
    toLower (C.mul a b) = D.mul (r.map a) (toLower b)
  target : ∀ {x y z} (a : C.hom x (i.obj y)) (b : D.hom y z),
    toLower (C.mul a (i.map b)) = D.mul (toLower a) b

namespace Reduction
variable (H : Reduction C D) {X Y : Shape C} {Z W : Shape D}

def down (f : Hom X (H.i.onShape Z)) : Hom (H.r.onShape X) Z :=
  ⟨f.outer,fun i j h => H.toLower (f.inner i j h)⟩

def up (g : Hom (H.r.onShape X) Z) : Hom X (H.i.onShape Z) :=
  ⟨g.outer,fun i j h => H.toHigher (g.inner i j h)⟩

theorem down_up (g : Hom (H.r.onShape X) Z) : H.down (H.up g) = g := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact H.lower _

theorem up_down (f : Hom X (H.i.onShape Z)) : H.up (H.down f) = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact H.higher _

theorem pre (a : Hom X Y) (b : Hom Y (H.i.onShape Z)) :
    H.down (mul a b) = mul (H.r.onHom a) (H.down b) := by
  refine Hom.ext rfl ?_
  intro i k h h'
  obtain ⟨j,u,v⟩ := split_cross (f := a.outer) (g := b.outer) h
  exact (congrArg (fun t => H.toLower (x := X.slot i) (y := Z.slot k) t)
    (component a b i j k u v h)).trans ((H.source _ _).trans
      (component (H.r.onHom a) (H.down b) i j k u v h').symm)

theorem post (a : Hom X (H.i.onShape Z)) (b : Hom Z W) :
    H.down (mul a (H.i.onHom b)) = mul (H.down a) b := by
  refine Hom.ext rfl ?_
  intro i k h h'
  obtain ⟨j,u,v⟩ := split_cross (f := a.outer) (g := b.outer) h
  exact (congrArg (fun t => H.toLower (x := X.slot i) (y := W.slot k) t)
    (component a (H.i.onHom b) i j k u v h)).trans ((H.target _ _).trans
      (component (H.down a) b i j k u v h').symm)

noncomputable def slots : Reduction (wreath C) (wreath D) where
  r := H.r.slots
  i := H.i.slots
  toLower := H.down
  toHigher := H.up
  lower := H.down_up
  higher := H.up_down
  source := H.pre
  target := H.post

/-- Collapsing all cells to the unique zero-shape. -/
def terminal (C : Cat) : Reduction C base where
  r := ⟨fun _ => (),fun _ => (),fun _ => rfl,fun _ _ => rfl⟩
  i := ⟨fun _ => C.pt,fun _ => C.unit C.pt,fun _ => rfl,fun _ _ => (C.left _).symm⟩
  toLower _ := ()
  toHigher _ := C.last _
  lower _ := rfl
  higher f := (C.unique f).symm
  source _ _ := rfl
  target _ _ := rfl

/-- The same construction in every finite dimension. -/
noncomputable def top : (n : Nat) → Reduction (theta (n+1)) (theta n)
  | 0 => terminal (theta 1)
  | n+1 => (top n).slots

/-- The map selecting the collapsed image of a shape. -/
def projection (x : C.Obj) := H.toHigher (x := x) (D.unit (H.r.obj x))

/-- Every map to a lower-dimensional target factors uniquely through
the projection, including maps that collapse further cells. -/
theorem factor {x : C.Obj} {y : D.Obj} (f : C.hom x (H.i.obj y)) :
    ∃ g : D.hom (H.r.obj x) y, C.mul (H.projection x) (H.i.map g) = f ∧
      ∀ h : D.hom (H.r.obj x) y, C.mul (H.projection x) (H.i.map h) = f → h = g := by
  have leg (g : D.hom (H.r.obj x) y) :
      H.toLower (C.mul (H.projection x) (H.i.map g)) = g := by
    rw [H.target]
    unfold projection
    rw [H.lower, D.left]
  refine ⟨H.toLower f, ?_, ?_⟩
  · exact (H.higher _).symm.trans ((congrArg (fun a => H.toHigher a) (leg _)).trans (H.higher f))
  · intro h e
    exact (leg h).symm.trans (congrArg (fun a => H.toLower a) e)

theorem theta_four {x : (theta 4).Obj} {y : (theta 3).Obj}
    (f : (theta 4).hom x ((top 3).i.obj y)) :
    ∃ g : (theta 3).hom ((top 3).r.obj x) y,
      (theta 4).mul ((top 3).projection x) ((top 3).i.map g) = f ∧
      ∀ h : (theta 3).hom ((top 3).r.obj x) y,
        (theta 4).mul ((top 3).projection x) ((top 3).i.map h) = f → h = g :=
  (top 3).factor f

end Reduction
end WeakUnits.Theta
