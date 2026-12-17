module
public import WeakUnits.Padding

@[expose] public section

/-!
# The extension obstruction for a groupoid target

For a diagram on a connected graph, a homotopy from a constant is
a cone of isomorphisms. Such cones exist exactly when every loop acts
trivially. Every pair of cones then has a unique compatible comparison.
Parallel edges and backward traversals are allowed.

This is the algebraic 1-type argument of the obstruction lemma. The
passage from the simplicial attaching square to this model is separate.
-/

namespace WeakUnits.Obstruction

universe u

variable {V : Type} {E : V → V → Sort u} {x y z : V}

/-- A finite route through directed edges, traversed in either direction. -/
inductive Route (E : V → V → Sort u) (x : V) : V → Type u where
  | start : Route E x x
  | next {y z : V} : Route E x y → E y z → Route E x z
  | prev {y z : V} : Route E x y → E z y → Route E x z

/-- A chosen base and reachability, including nonemptiness of the graph. -/
def Connected (E : V → V → Sort u) (x : V) : Prop := ∀ y, Nonempty (Route E x y)

/-- Follow p and return along q in reverse order. -/
def backtrack {z : V} : (q : Route E y z) → (p : Route E x z) → Route E x y
  | .start, p => p
  | .next q e, p => backtrack q (.prev p e)
  | .prev q e, p => backtrack q (.next p e)

/-- A family of sets with mutually inverse transports on each edge. -/
structure System (E : V → V → Sort u) where
  fiber : V → Type
  act : ∀ {x y}, E x y → fiber x → fiber y
  inv : ∀ {x y}, E x y → fiber y → fiber x
  left : ∀ {x y} (e : E x y) a, inv e (act e a) = a
  right : ∀ {x y} (e : E x y) a, act e (inv e a) = a

namespace System

variable (T : System E)

/-- Endpoint of a lift with given initial value. -/
def lift {y : V} : Route E x y → T.fiber x → T.fiber y
  | .start, a => a
  | .next p e, a => T.act e (lift p a)
  | .prev p e, a => T.inv e (lift p a)

/-- A value invariant under all monodromy at its vertex. -/
def Fixed (x : V) (a : T.fiber x) : Prop := ∀ p : Route E x x, T.lift p a = a

/-- An edge-compatible choice in every fibre. -/
def Coherent (s : ∀ y, T.fiber y) : Prop := ∀ {x y} (e : E x y), T.act e (s x) = s y

theorem lift_backtrack (q : Route E y z) (p : Route E x z) (a : T.fiber x) :
    T.lift q (T.lift (backtrack q p) a) = T.lift p a := by
  induction q with
  | start => rfl
  | next q e ih =>
    simp only [lift, backtrack, ih, T.right]
  | prev q e ih =>
    simp only [lift, backtrack, ih, T.left]

theorem independent {a : T.fiber x} (h : T.Fixed x a) (p q : Route E x y) :
    T.lift p a = T.lift q a := by
  have e := T.lift_backtrack p q a
  rw [h] at e
  exact e

theorem lift_coherent {s : ∀ v, T.fiber v} (h : T.Coherent s) (p : Route E x y) :
    T.lift p (s x) = s y := by
  induction p with
  | start => rfl
  | next p e ih => rw [lift, ih, h e]
  | prev p e ih => rw [lift, ih, ← h e, T.left]

theorem determined (c : Connected E x) {s t : ∀ v, T.fiber v}
    (hs : T.Coherent s) (ht : T.Coherent t) (e : s x = t x) : s = t := by
  funext y
  obtain ⟨p⟩ := c y
  exact ((T.lift_coherent hs p).symm.trans (congrArg (T.lift p) e)).trans
    (T.lift_coherent ht p)

/-- Evaluation at the base gives precisely the monodromy-fixed elements,
each with a unique global section. -/
theorem section_iff (c : Connected E x) (a : T.fiber x) :
    T.Fixed x a ↔ ∃ s, T.Coherent s ∧ s x = a ∧
      ∀ t, T.Coherent t → t x = a → t = s := by
  constructor
  · intro h
    let p := fun y => Classical.choice (c y)
    let s := fun y => T.lift (p y) a
    have hs : T.Coherent s := by
      intro i j e
      exact T.independent h (.next (p i) e) (p j)
    have v : s x = a := h (p x)
    exact ⟨s, hs, v, fun _ ht w => T.determined c ht hs (w.trans v.symm)⟩
  · rintro ⟨s, hs, rfl, _⟩
    exact fun p => T.lift_coherent hs p

end System

/-- A small groupoid with composition written in execution order. -/
structure Groupoid where
  Obj : Type
  Hom : Obj → Obj → Type
  one : ∀ x, Hom x x
  mul : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  rev : ∀ {x y}, Hom x y → Hom y x
  assoc : ∀ {w x y z} (a : Hom w x) (b : Hom x y) (d : Hom y z),
    mul (mul a b) d = mul a (mul b d)
  unitL : ∀ {x y} (a : Hom x y), mul (one x) a = a
  unitR : ∀ {x y} (a : Hom x y), mul a (one y) = a
  revL : ∀ {x y} (a : Hom x y), mul (rev a) a = one y
  revR : ∀ {x y} (a : Hom x y), mul a (rev a) = one x

/-- A map into the groupoid on vertices and edges. Face equations
may be imposed separately, since only edge routes enter the criterion. -/
structure Diagram (E : V → V → Sort u) (G : Groupoid) where
  obj : V → G.Obj
  edge : ∀ {x y}, E x y → G.Hom (obj x) (obj y)

variable {G : Groupoid}

namespace Diagram

variable (D : Diagram E G)

/-- The evaluation fibre over the diagram. Each leg is invertible. -/
structure Cone where
  point : G.Obj
  leg : ∀ i, G.Hom point (D.obj i)
  commute : ∀ {i j} (e : E i j), G.mul (leg i) (D.edge e) = leg j

/-- Parallel transport on the possible legs from a prescribed point. -/
def legs (o : G.Obj) : System E where
  fiber i := G.Hom o (D.obj i)
  act e a := G.mul a (D.edge e)
  inv e a := G.mul a (G.rev (D.edge e))
  left e a := by rw [G.assoc, G.revR, G.unitR]
  right e a := by rw [G.assoc, G.revL, G.unitR]

/-- Every loop based at x maps to the identity in the target groupoid. -/
def Null (x : V) : Prop :=
  (D.legs (D.obj x)).Fixed x (G.one (D.obj x))

/-- The comparison condition in the fibre of the constant-diagram functor. -/
def Compatible (s t : D.Cone) (f : G.Hom s.point t.point) : Prop :=
  ∀ y, G.mul f (t.leg y) = s.leg y

/-- A nonempty groupoid with a unique comparison between any two objects. -/
def Contractible : Prop :=
  Nonempty D.Cone ∧ ∀ s t : D.Cone, ∃ f, D.Compatible s t f ∧
    ∀ g, D.Compatible s t g → g = f

theorem extend_iff (c : Connected E x) : Nonempty D.Cone ↔ D.Null x := by
  constructor
  · rintro ⟨s⟩
    let t := fun y => G.mul (G.rev (s.leg x)) (s.leg y)
    have h : (D.legs (D.obj x)).Coherent t := by
      intro i j e
      exact (G.assoc _ _ _).trans (congrArg (G.mul _) (s.commute e))
    intro p
    have a := (D.legs (D.obj x)).lift_coherent h p
    have ht : t x = G.one (D.obj x) := G.revL _
    rw [ht] at a
    exact a
  · intro h
    obtain ⟨s, hs, _, _⟩ := ((D.legs (D.obj x)).section_iff c _).mp h
    exact ⟨⟨D.obj x, s, hs⟩⟩

theorem unique_comparison (c : Connected E x) (s t : D.Cone) :
    ∃ f, D.Compatible s t f ∧ ∀ g, D.Compatible s t g → g = f := by
  let f := G.mul (s.leg x) (G.rev (t.leg x))
  let r := fun i => G.mul f (t.leg i)
  have hr : (D.legs s.point).Coherent r := by
    intro i j e
    exact (G.assoc _ _ _).trans (congrArg (G.mul _) (t.commute e))
  have hx : r x = s.leg x := by
    unfold r f
    rw [G.assoc, G.revL, G.unitR]
  have h := (D.legs s.point).determined c hr (t := s.leg) s.commute hx
  refine ⟨f, fun i => congrFun h i, ?_⟩
  intro g hg
  unfold f
  rw [← hg x, G.assoc, G.revR, G.unitR]

/-- Groupoid form of the obstruction criterion and uniqueness of a
nullhomotopy with variable cone point. -/
theorem contractible_iff (c : Connected E x) : D.Contractible ↔ D.Null x :=
  ⟨fun h => (D.extend_iff c).mp h.1,
   fun h => ⟨(D.extend_iff c).mpr h, D.unique_comparison c⟩⟩

/-- In a 0-type, every inhabited hom set has exactly one arrow. -/
theorem thin_target (c : Connected E x) (thin : ∀ a b, Subsingleton (G.Hom a b)) :
    D.Contractible := by
  apply (D.contractible_iff c).mpr
  intro p
  exact (thin _ _).elim _ _

end Diagram

namespace Padded

open WeakUnits.Padding

variable {B W : Type} {F : Frame B W}

/-- Restrict the transport to old cuts by setting each height to the midpoint. -/
def pull (T : Transport F) : System (Flag F) where
  fiber i := T.fiber (old F i)
  act e a := T.act (midpoint_arrow e) a
  inv e a := T.inv (midpoint_arrow e) a
  left e := T.left (midpoint_arrow e)
  right e := T.right (midpoint_arrow e)

theorem lift_walk (T : Transport F) {i j : Cut F} (p : Route (Flag F) i j)
    (a : T.fiber (old F i)) : Walk T i a j ((pull T).lift p a) := by
  induction p with
  | start => exact .nil
  | next _ e ih => exact .next ih e (midpoint_arrow e)
  | prev _ e ih => exact .prev ih e (midpoint_arrow e)

/-- Monodromy of a pulled-back system vanishes, without connectedness. -/
theorem fixed (T : Transport F) (i : Cut F) (a : (pull T).fiber i) : (pull T).Fixed i a :=
  fun p => null_loop T i (lift_walk T p a)

/-- Any prescribed leg at the base extends uniquely over its connected
old-cut graph. -/
theorem based_section (T : Transport F) (i : Cut F) (h : Connected (Flag F) i)
    (a : (pull T).fiber i) :
    ∃ s, (pull T).Coherent s ∧ s i = a ∧
      ∀ t, (pull T).Coherent t → t i = a → t = s :=
  ((pull T).section_iff h a).mp (fixed T i a)

/-- Flatness on the triangles of the padded slice graph. -/
def Flat (D : Diagram (Arrow F) G) : Prop :=
  ∀ {s t u} (p : Arrow F s t) (q : Arrow F t u) (r : Arrow F s u),
    G.mul (D.edge p) (D.edge q) = D.edge r

/-- An obstruction diagram pulled back along the midpoint map. -/
def restrict (D : Diagram (Arrow F) G) : Diagram (Flag F) G where
  obj x := D.obj (old F x)
  edge e := D.edge (midpoint_arrow e)

/-- Flatness gives the composition law for the system of cone legs. -/
def system (D : Diagram (Arrow F) G) (flat : Flat D) (o : G.Obj) : Transport F where
  fiber := (D.legs o).fiber
  act := (D.legs o).act
  inv := (D.legs o).inv
  left := (D.legs o).left
  right := (D.legs o).right
  comp p q r a := (G.assoc a (D.edge p) (D.edge q)).trans (congrArg (G.mul a) (flat p q r))

/-- A flat diagram on the padded slices has a contractible groupoid of
extensions after restriction to any connected graph of old cuts. -/
theorem extension (D : Diagram (Arrow F) G) (flat : Flat D)
    (i : Cut F) (h : Connected (Flag F) i) : (restrict D).Contractible := by
  apply ((restrict D).contractible_iff h).mpr
  exact fixed (system D flat ((restrict D).obj i)) i (G.one _)

end Padded

section Restriction

variable {U : Type} {A : U → U → Prop} {R : V → V → Prop}
  (f : U → V) (map : ∀ {i j}, A i j → R (f i) (f j))

/-- A map of graphs induces a map of zigzags. -/
def imagePath {i j : U} : Route A i j → Route R (f i) (f j)
  | .start => .start
  | .next p e => .next (imagePath p) (map e)
  | .prev p e => .prev (imagePath p) (map e)

/-- Restrict any diagram to an indexed family of vertices and edges. -/
def reindex (D : Diagram R G) : Diagram A G where
  obj i := D.obj (f i)
  edge e := D.edge (map e)

theorem lift_image (D : Diagram R G) (o : G.Obj) {i j : U}
    (p : Route A i j) (a : G.Hom o (D.obj (f i))) :
    ((reindex f map D).legs o).lift p a =
      (D.legs o).lift (imagePath f map p) a := by
  induction p with
  | start => rfl
  | next p e ih => exact congrArg (fun b => G.mul b (D.edge (map e))) ih
  | prev p e ih => exact congrArg (fun b => G.mul b (G.rev (D.edge (map e)))) ih

theorem null_image (D : Diagram R G) {i : U} (h : D.Null (f i)) :
    (reindex f map D).Null i := by
  intro p
  exact (lift_image f map D _ p (G.one (D.obj (f i)))).trans (h (imagePath f map p))

end Restriction

namespace Padded

open WeakUnits.Padding

variable {B W : Type} {F : Frame B W} {A : V → V → Prop}

/-- The connected source may carry further labels on its old cuts. No
connectedness of the entire set of projected slices is necessary. -/
theorem indexed_extension (D : Diagram (Arrow F) G) (flat : Flat D)
    (f : V → Cut F) (map : ∀ {i j}, A i j → Flag F (f i) (f j))
    (c : Connected A x) :
    (reindex f map (restrict D)).Contractible := by
  apply (Diagram.contractible_iff _ c).mpr
  apply null_image
  exact fixed (system D flat ((restrict D).obj (f x))) (f x) (G.one _)

/-- Even before connectedness is known, the cone vertex of the padding
construction gives an extension with a specified point. -/
theorem cone_exists (D : Diagram (Arrow F) G) (flat : Flat D) :
    ∃ t : (restrict D).Cone, t.point = D.obj (cone F) := by
  let T := system D flat (D.obj (cone F))
  let a : T.fiber (cone F) := G.one _
  refine ⟨⟨D.obj (cone F), fun x => potential T x a, ?_⟩, rfl⟩
  intro i j e
  exact potential_natural T e (midpoint_arrow e) a

end Padded

namespace Example

open WeakUnits.Padding WeakUnits.Padding.Square

/-- The old-cut graph before subdivision inserts the four vertices Tᵢₖ. -/
inductive Vertex where
  | left (k : Bool)
  | right (i : Bool)

open Vertex

/-- Each left cut can be followed by either right cut. -/
inductive Edge : Vertex → Vertex → Prop where
  | cross (k i : Bool) : Edge (left k) (right i)

theorem connected : Connected Edge (left false) := by
  intro y
  cases y with
  | left k => exact ⟨.prev (.next .start (.cross false false)) (.cross k false)⟩
  | right i => exact ⟨.next .start (.cross false i)⟩

/-- Realization of the four vertices by old cuts of the nine-box diagram. -/
def cut : Vertex → Cut diagram
  | left k => L k
  | right i => R i

theorem flag {x y : Vertex} (e : Edge x y) : Flag diagram (cut x) (cut y) := by
  cases e with
  | cross k i => exact edge k i

/-- One object with integer automorphism group. -/
def circle : Groupoid where
  Obj := Unit
  Hom _ _ := Int
  one _ := 0
  mul a b := a + b
  rev a := -a
  assoc := Int.add_assoc
  unitL := Int.zero_add
  unitR := Int.add_zero
  revL := Int.add_left_neg
  revR := Int.add_right_neg

/-- The weight-one edge of the unpadded square. -/
noncomputable def obstruction : Diagram Edge circle where
  obj _ := ()
  edge {x y} _ := weight (cut x) (cut y)

/-- Tracing the square once yields an integer period of one. -/
def once : Route Edge (left false) (left false) :=
  .prev (.next (.prev (.next .start (.cross false false)) (.cross true false))
    (.cross true true)) (.cross false true)

theorem period : (obstruction.legs ()).lift once (0 : Int) = (1 : Int) := by
  change 0 + weight (L false) (R false) + -weight (L true) (R false) +
    weight (L true) (R true) + -weight (L false) (R true) = 1
  simp [weight, L, R, leftSide, rightSide]

theorem unpadded : ¬ Nonempty obstruction.Cone := by
  intro e
  have h := (obstruction.extend_iff connected).mp e once
  have k : (1 : Int) = 0 := period.symm.trans h
  exact (by decide : (1 : Int) ≠ 0) k

/-- Every flat obstruction factoring through padding has a contractible
extension groupoid on this same four-vertex graph. -/
theorem padded (D : Diagram (Arrow diagram) G) (h : Padded.Flat D) :
    (reindex cut flag (Padded.restrict D)).Contractible :=
  Padded.indexed_extension D h cut flag connected

end Example

namespace Diagram

/-- A change of labelling with invertible pointwise components and
a commutative square at every edge. -/
structure Homotopy (D D' : Diagram E G) where
  atVertex : ∀ x, G.Hom (D.obj x) (D'.obj x)
  natural : ∀ {x y} (e : E x y),
    G.mul (D.edge e) (atVertex y) = G.mul (atVertex x) (D'.edge e)

variable {D D' : Diagram E G}

/-- Reverse the given change of labelling. -/
def Homotopy.reverse (h : Homotopy D D') : Homotopy D' D where
  atVertex x := G.rev (h.atVertex x)
  natural {x y} e := by
    have p := congrArg (fun a => G.mul (G.mul (G.rev (h.atVertex x)) a)
      (G.rev (h.atVertex y))) (h.natural e)
    rw [G.assoc, G.assoc (D.edge e), G.revR, G.unitR, ← G.assoc (G.rev (h.atVertex x))
      (h.atVertex x), G.revL, G.unitL] at p
    exact p.symm

/-- Postcompose the legs by a change of labelling. -/
def Homotopy.change (h : Homotopy D D') (s : D.Cone) : D'.Cone where
  point := s.point
  leg i := G.mul (s.leg i) (h.atVertex i)
  commute e := by rw [G.assoc, ← h.natural, ← G.assoc, s.commute]

theorem change_iff (h : Homotopy D D') : Nonempty D.Cone ↔ Nonempty D'.Cone :=
  ⟨fun ⟨s⟩ => ⟨h.change s⟩, fun ⟨t⟩ => ⟨h.reverse.change t⟩⟩

theorem compatible_inverse {s t : D.Cone} {f : G.Hom s.point t.point}
    (h : D.Compatible s t f) : D.Compatible t s (G.rev f) := by
  intro i
  rw [← h i, ← G.assoc, G.revL, G.unitL]

/-- The fibre groupoid over an edge diagram. -/
def extensions (D : Diagram E G) : Groupoid where
  Obj := D.Cone
  Hom s t := {f : G.Hom s.point t.point // D.Compatible s t f}
  one s := ⟨G.one s.point, fun _ => G.unitL _⟩
  mul f g := ⟨G.mul f.val g.val, fun i => by rw [G.assoc, g.property i, f.property i]⟩
  rev f := ⟨G.rev f.val, compatible_inverse f.property⟩
  assoc _ _ _ := Subtype.ext (G.assoc _ _ _)
  unitL _ := Subtype.ext (G.unitL _)
  unitR _ := Subtype.ext (G.unitR _)
  revL _ := Subtype.ext (G.revL _)
  revR _ := Subtype.ext (G.revR _)

theorem indiscrete (c : Connected E x) (s t : D.Cone) :
    Nonempty (D.extensions.Hom s t) ∧ Subsingleton (D.extensions.Hom s t) := by
  obtain ⟨f, hf, hu⟩ := D.unique_comparison c s t
  exact ⟨⟨⟨f,hf⟩⟩, ⟨fun g k => Subtype.ext ((hu _ g.property).trans (hu _ k.property).symm)⟩⟩

end Diagram

open WeakUnits.Padding

/-- The restricted obstruction may factor only up to an invertible
change of labels. A cone on the whole padded graph is unnecessary. -/
theorem factorization {B W : Type} {F : Frame B W} {A : V → V → Prop}
    (D : Diagram (Arrow F) G) (flat : Padded.Flat D)
    (f : V → Cut F) (map : ∀ {i j}, A i j → Flag F (f i) (f j))
    (c : Connected A x) (Q : Diagram A G)
    (h : Diagram.Homotopy Q (reindex f map (Padded.restrict D))) :
    Q.Contractible :=
  ⟨(Diagram.change_iff h).mpr (Padded.indexed_extension D flat f map c).1,
    Q.unique_comparison c⟩

namespace Example

/-- The old square's nonzero obstruction rules out even a factorization
up to change of labels through a flat padded diagram. -/
theorem no_factorization (D : Diagram (Arrow Square.diagram) circle) (flat : Padded.Flat D) :
    ¬ Nonempty (Diagram.Homotopy obstruction (reindex cut flag (Padded.restrict D))) := by
  rintro ⟨h⟩
  exact unpadded (factorization D flat cut flag connected obstruction h).1

end Example
end WeakUnits.Obstruction
