module
public import WeakUnits.GraphWalk

@[expose] public section

/-!
# Evaluations on composable walks only

An evaluation has values over individual arrows and object pairs.
The compatibility and equation laws below are required only on
values above legal composites. Values may carry extra data.
-/
namespace WeakUnits.Rewriting
variable {E : Type} {P : Rules} {Z : Three P}
    {G : Incidence E} {A : Algebra E}

def Incidence.Compatible (G : Incidence E) (A : Algebra E) :=
  ∀ a x y, G.Walk x (A.src a) y ↔ G.Walk x (A.dst a) y

theorem Incidence.Legal.lower {G : Incidence P.Edge} (h : G.Legal P.sig) :
    G.Compatible (free P) := fun a => Cell.walk a h

theorem Incidence.Legal.higher {G : Incidence P.Edge} (h : G.Legal P.sig) (Z : Three P) :
    G.Compatible (threeAlgebra Z) := fun a => Cell.walk (Cell3.src a) h

structure Display (G : Incidence E) (A : Algebra E) where
  compatible : G.Compatible A
  Val : Type
  valid : G.Obj → G.Obj → A.hom → Val → Prop
  walk : ∀ {x y a u}, valid x y a u → G.Walk x (A.src a) y
  id : G.Obj → List E → Val
  seq : Val → Val → Val
  tensor : Val → Val → Val
  identity : ∀ {x y l}, G.Walk x l y → valid x y (A.id l) (id x l)
  sequence : ∀ {x y a b u v}, valid x y a u → valid x y b v → A.dst a = A.src b →
    valid x y (A.seq a b) (seq u v)
  juxtapose : ∀ {x y z a b u v}, valid x y a u → valid y z b v →
    valid x z (A.tensor a b) (tensor u v)
  left : ∀ {x y a u}, valid x y a u → seq (id x (A.src a)) u = u
  right : ∀ {x y a u}, valid x y a u → seq u (id x (A.dst a)) = u
  assoc : ∀ {x y a b c u v w}, valid x y a u → valid x y b v → valid x y c w →
    A.dst a = A.src b → A.dst b = A.src c → seq (seq u v) w = seq u (seq v w)
  tensor_id : ∀ {x y z l k}, G.Walk x l y → G.Walk y k z →
    tensor (id x l) (id y k) = id x (l ++ k)
  start : ∀ {x y a u}, valid x y a u → tensor (id x []) u = u
  stop : ∀ {x y a u}, valid x y a u → tensor u (id y []) = u
  horizontal : ∀ {i j k l a b c u v w}, valid i j a u → valid j k b v → valid k l c w →
    tensor (tensor u v) w = tensor u (tensor v w)
  interchange : ∀ {x y z a b c d u v w t},
    valid x y a u → valid x y b v → valid y z c w → valid y z d t →
    A.dst a = A.src b → A.dst c = A.src d →
    tensor (seq u v) (seq w t) = seq (tensor u w) (tensor v t)

namespace Display
variable (D : Display G A)

/-- Values at every legal choice of endpoints. Illegal words need no
choice. An empty word can have a different value at each object. -/
structure Family where
  base : A.hom
  get : ∀ x y, G.Walk x (A.src base) y → D.Val
  ok : ∀ {x y} (w : G.Walk x (A.src base) y), D.valid x y base (get x y w)

namespace Family
variable {D} {a b c d : D.Family} {x y z : G.Obj}

theorem ext (h : a.base = b.base)
    (k : ∀ x y u v, a.get x y u = b.get x y v) : a = b := by
  rcases a with ⟨a,u,h1⟩
  rcases b with ⟨b,v,h2⟩
  change a = b at h
  subst b
  have e : u = v := funext fun x => funext fun y => funext fun w => k x y w w
  subst v
  rfl

theorem advance (e : A.dst a.base = A.src b.base) (u : G.Walk x (A.src a.base) y) :
    G.Walk x (A.src b.base) y := e ▸ (D.compatible _ _ _).mp u

def unit (D : Display G A) (l : List E) : D.Family where
  base := A.id l
  get x _ _ := D.id x l
  ok w := D.identity (by rwa [A.src_id] at w)

def together (a b : D.Family) (e : A.dst a.base = A.src b.base) : D.Family where
  base := A.seq a.base b.base
  get x y w :=
    let u : G.Walk x (A.src a.base) y := (A.src_seq e) ▸ w
    D.seq (a.get x y u) (b.get x y (advance e u))
  ok _ := D.sequence (a.ok _) (b.ok _) e

noncomputable def seq (a b : D.Family) : D.Family := by
  classical
  exact if h : A.dst a.base = A.src b.base then a.together b h else a

theorem base_seq (h : A.dst a.base = A.src b.base) : (a.seq b).base = A.seq a.base b.base := by
  rw [seq,dite_eq_left h]; rfl

theorem seq_get (h : A.dst a.base = A.src b.base) (w : G.Walk x (A.src (a.seq b).base) y)
    (u : G.Walk x (A.src a.base) y) (v : G.Walk x (A.src b.base) y) :
    (a.seq b).get x y w = D.seq (a.get x y u) (b.get x y v) := by
  have e : a.seq b = a.together b h := by rw [seq,dite_eq_left h]
  revert w
  rw [e]; intro; rfl

theorem middle (a b : D.Family) (w : G.Walk x (A.src (A.tensor a.base b.base)) z) :
    ∃ y, G.Walk x (A.src a.base) y ∧ G.Walk y (A.src b.base) z :=
  Incidence.Walk.split (by rwa [A.src_tensor] at w)

noncomputable def tensor (a b : D.Family) : D.Family where
  base := A.tensor a.base b.base
  get x z w :=
    let m := middle a b w
    D.tensor (a.get x m.choose m.choose_spec.1) (b.get m.choose z m.choose_spec.2)
  ok _ := D.juxtapose (a.ok _) (b.ok _)

theorem tensor_get (w : G.Walk x (A.src (a.tensor b).base) z)
    (u : G.Walk x (A.src a.base) y) (v : G.Walk y (A.src b.base) z) :
    (a.tensor b).get x z w = D.tensor (a.get x y u) (b.get y z v) := by
  obtain rfl := u.dst_eq (middle a b w).choose_spec.1
  rfl

theorem both (a b : D.Family) (u : G.Walk x (A.src a.base) y)
    (v : G.Walk y (A.src b.base) z) : G.Walk x (A.src (a.tensor b).base) z := by
  change G.Walk x (A.src (A.tensor _ _)) z
  rw [A.src_tensor]; exact u.append v

end Family
end Display
end WeakUnits.Rewriting
