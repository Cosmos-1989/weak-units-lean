module
public import WeakUnits.Rezk

@[expose] public section

/-!
# Maps from a preorder nerve to one level of the relative Rezk nerve

In §13, a sphere test is given by an actual simplicial map. We reconstruct
the grid from its vertex and edge values. Its composition law follows from
triangles, and all higher simplices are forced by the restrictions to
their vertices and edges. The argument uses every monotone map, including
degeneracies. No finiteness condition on the preorder is needed.
-/
namespace WeakUnits.Rezk

open WeakUnits.Ordinary WeakUnits.CutMaps WeakUnits.Tamsamani
open WeakUnits.CutMaps.Nerve (Simplex ordinal)

universe u v w z
variable {C : Relative.{u,v}} {D : Relative.{w,z}} {J K : Thin} {m n : Nat}

/-- Simplicial maps from the nerve of J. For K = [k] the codomain in
degree n is exactly the grid in bidegree (k,n) of the relative Rezk nerve. -/
structure NerveTest (C : Relative) (J K : Thin) where
  app : ∀ {n}, Simplex J n → Grid C (ordinal n) K
  natural : ∀ {m n} (a : Delta m n) (s : Simplex J n),
    app (thenMap (ordinalMap a) s) = pull (ordinalMap a) (same K) (app s)

namespace NerveTest

def ofGrid (A : Grid C J K) : NerveTest C J K where
  app s := pull s (same K) A
  natural _ _ := rfl

theorem ext {F G : NerveTest C J K} (h : ∀ n (s : Simplex J n), F.app s = G.app s) :
    F = G := by
  cases F
  cases G
  dsimp at h
  cases funext fun n => funext (h n)
  rfl

/-- Bundle the two ends of a morphism, so transport across the equality
of two restricted diagrams can be expressed as ordinary equality. -/
structure Arc (C : Relative) where
  src : C.Obj
  tgt : C.Obj
  arr : C.Hom src tgt

def pack {x y : C.Obj} (f : C.Hom x y) : Arc C := ⟨x,y,f⟩

theorem pack_inj {x y : C.Obj} {f g : C.Hom x y} (e : pack (C := C) f = pack g) : f = g := by
  cases e
  rfl

def Arc.read (a : Arc C) {x y : C.Obj} (h : a.src = x) (k : a.tgt = y) : C.Hom x y :=
  h ▸ k ▸ a.arr

theorem Arc.recover (a : Arc C) {x y : C.Obj} (h : a.src = x) (k : a.tgt = y) :
    pack (C := C) (a.read h k) = a := by
  subst x y
  rfl

theorem mul_transport {x y z x' y' z' : C.Obj}
    {f : C.Hom x y} {g : C.Hom y z} {h : C.Hom x z}
    {f' : C.Hom x' y'} {g' : C.Hom y' z'} {h' : C.Hom x' z'}
    (a : pack (C := C) f = pack f') (b : pack (C := C) g = pack g')
    (c : pack (C := C) h = pack h') (e : C.mul f' g' = h') : C.mul f g = h := by
  cases a
  cases b
  cases c
  exact e

def vertex (s : J.Obj) := constant (ordinal 0) (Y := J) s

def edge {s t : J.Obj} (e : J.le s t) : Simplex J 1 where
  app i := if (show Fin 2 from i).val = 0 then s else t
  mono := by
    intro i j h
    change Fin 2 at i j
    change i ≤ j at h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        first | exact J.refl _ | exact e | omega

def triangle {s t r : J.Obj} (a : J.le s t) (b : J.le t r) : Simplex J 2 where
  app i := if (show Fin 3 from i).val = 0 then s else
    if (show Fin 3 from i).val = 1 then t else r
  mono := by
    intro i j h
    change Fin 3 at i j
    change i ≤ j at h
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
        first | exact J.refl _ | exact a | exact b | exact J.trans a b | omega

variable (F : NerveTest C J K)

def obj (s : J.Obj) (i : K.Obj) : C.Obj :=
  (F.app (vertex (J := J) s)).val.atPos (0 : Fin 1) i

theorem at_vertex (S : Simplex J n) (s : Fin (n+1)) (i : K.Obj) :
    (F.app S).val.atPos s i = F.obj (S.app s) i :=
  congrArg (fun T : Grid C (ordinal 0) K => T.val.atPos (0 : Fin 1) i)
    (F.natural (Delta.point s) S).symm

def raw {s t : J.Obj} {i j : K.Obj} (e : J.le s t) (d : K.le i j) : Arc C :=
  pack (C := C) ((F.app (edge e)).val.act (s := (0 : Fin 2)) (t := (1 : Fin 2))
    (show (0 : Fin 2) ≤ 1 by decide) d)

def arrow {s t : J.Obj} {i j : K.Obj} (e : J.le s t) (d : K.le i j) :
    C.Hom (F.obj s i) (F.obj t j) :=
  (F.raw e d).read (F.at_vertex (edge e) 0 i) (F.at_vertex (edge e) 1 j)

theorem edge_sub (S : Simplex J n) {s t : Fin (n+1)} (e : s ≤ t) :
    edge (J := J) (S.mono (x := s) (y := t) e) = thenMap (ordinalMap (Delta.edge s t e)) S := by
  apply map_eq
  intro i
  change Fin 2 at i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

theorem at_edge (S : Simplex J n) {s t : Fin (n+1)} (e : s ≤ t) {i j : K.Obj} (d : K.le i j) :
    pack (C := C) (F.arrow (S.mono (x := s) (y := t) e) d) =
    pack (C := C) ((F.app S).val.act (s := s) (t := t) e d) := by
  refine (Arc.recover _ _ _).trans ?_
  have eq := (congrArg (fun u => F.app u) (edge_sub S e)).trans (F.natural _ _)
  exact congrArg (fun T : Grid C (ordinal 1) K => pack (C := C)
    (T.val.act (s := (0 : Fin 2)) (t := (1 : Fin 2)) (show (0 : Fin 2) ≤ 1 by decide) d)) eq

theorem unit (s : J.Obj) (i : K.Obj) :
    F.arrow (J.refl s) (K.refl i) = C.one (F.obj s i) := by
  have first := F.at_edge (vertex (J := J) s) (s := 0) (t := 0) (Fin.le_refl _) (K.refl i)
  apply pack_inj (C := C)
  exact first.trans (congrArg (fun a => pack (C := C) a)
    ((F.app (vertex (J := J) s)).val.unit (0 : Fin 1) i))

theorem law {s t r : J.Obj} {i j k : K.Obj} (a : J.le s t) (b : J.le t r)
    (c : K.le i j) (d : K.le j k) :
    C.mul (F.arrow a c) (F.arrow b d) = F.arrow (J.trans a b) (K.trans c d) := by
  let S := triangle a b
  have ab : (0 : Fin 3) ≤ 1 := by decide
  have bc : (1 : Fin 3) ≤ 2 := by decide
  exact mul_transport (C := C) (F.at_edge S ab c) (F.at_edge S bc d)
    (F.at_edge S (Fin.le_trans ab bc) (K.trans c d))
    ((F.app S).val.law (s := (0 : Fin 3)) (t := (1 : Fin 3)) (u := (2 : Fin 3)) ab bc c d)

theorem weak_transport {x y x' y' : C.Obj} {f : C.Hom x y} {g : C.Hom x' y'}
    (e : pack (C := C) f = pack g) (h : C.weak g) : C.weak f := by
  cases e
  exact h

/-- Evaluation on zero- and one-simplices determines a functor on
the product. All vertical arrows are weak because the image of an
edge lies in the relative nerve. -/
def recover : Grid C J K where
  val := ⟨F.obj, F.arrow, F.unit, F.law⟩
  property := by
    intro s t h i
    have zeroOne : (0 : Fin 2) ≤ 1 := by decide
    exact weak_transport (C := C) (F.at_edge (edge h) zeroOne (K.refl i))
      ((F.app (edge h)).property (s := (0 : Fin 2)) (t := (1 : Fin 2)) zeroOne i)

theorem grid_ext {A B : Grid C J K}
    (pt : ∀ s i, A.val.atPos s i = B.val.atPos s i)
    (arr : ∀ {s t i j} (h : J.le s t) (k : K.le i j),
      pack (C := C) (A.val.act h k) = pack (C := C) (B.val.act h k)) : A = B := by
  rcases A with ⟨⟨a,f,_,_⟩,_⟩
  rcases B with ⟨⟨b,g,_,_⟩,_⟩
  dsimp at pt arr
  have eq : a = b := funext fun s => funext (pt s)
  subst b
  have e : @f = @g := funext fun s => funext fun t => funext fun i => funext fun j =>
    funext fun h => funext fun k => pack_inj (C := C) (@arr s t i j h k)
  subst g
  rfl

theorem of_recover : ofGrid F.recover = F := by
  apply ext
  intro n S
  refine grid_ext (fun s i => (F.at_vertex S s i).symm) ?_
  intro s t i j h k
  exact F.at_edge S (s := s) (t := t) h k

theorem recover_of (A : Grid C J K) : (ofGrid A).recover = A := by
  refine grid_ext (fun _ _ => rfl) ?_
  intro s t i j h k
  exact (ofGrid A).at_edge (edge h) (s := 0) (t := 1) (by decide) k

/-- Full faithfulness on all thin test categories, including finite
posets. Neither triangulations nor the existence of sphere
representatives are hypotheses of this classification. -/
theorem unique_grid :
    ∃ A : Grid C J K, ofGrid A = F ∧ ∀ B : Grid C J K, ofGrid B = F → B = A := by
  refine ⟨F.recover,F.of_recover,?_⟩
  intro B e
  exact (recover_of B).symm.trans (congrArg recover e)

theorem classification (C : Relative) (J K : Thin) :
    Function.Injective (ofGrid (C := C) (J := J) (K := K)) ∧
    Function.Surjective (ofGrid (C := C) (J := J) (K := K)) :=
  ⟨Function.LeftInverse.injective (fun A => recover_of A),
    Function.RightInverse.surjective (fun F => of_recover F)⟩


/-- A prism of actual simplicial maps. -/
structure Prism (a b : NerveTest C J K) where
  fill : ∀ {n}, Simplex J n → Simplex Nerve.interval n → Grid C (ordinal n) K
  natural : ∀ {m n} (f : Delta m n) (s : Simplex J n) (t : Simplex Nerve.interval n),
    fill (thenMap (ordinalMap f) s) (thenMap (ordinalMap f) t) =
      pull (ordinalMap f) (same K) (fill s t)
  first : ∀ {n} (s : Simplex J n),
    fill s (constant _ (Y := Nerve.interval) false) = a.app s
  last : ∀ {n} (s : Simplex J n),
    fill s (constant _ (Y := Nerve.interval) true) = b.app s

inductive Homotopic : NerveTest C J K → NerveTest C J K → Prop
  | step {a b} : Prism a b → Homotopic a b
  | rev {a b} : Homotopic a b → Homotopic b a
  | join {a b c} : Homotopic a b → Homotopic b c → Homotopic a c

theorem prism_of {A B : Grid C J K} (laws : WeakLaws C) (p : Path A B) :
    Homotopic (ofGrid A) (ofGrid B) := by
  induction p with
  | @step A B t =>
    exact .step ⟨prism (A := A) (B := B) laws t,fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | refl A => exact .step ⟨fun s _ => pull s (same K) A,fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | rev _ ih => exact .rev ih
  | join _ _ ih jh => exact .join ih jh

/-- Product with the interval as a thin category. Its nerve is the
product of the two ordinary nerves. -/
def cylinder (J : Thin) : Thin where
  Obj := J.Obj × Bool
  le a b := J.le a.1 b.1 ∧ (a.2 = true → b.2 = true)
  refl _ := ⟨J.refl _, id⟩
  trans a b := ⟨J.trans a.1 b.1,fun t => b.2 (a.2 t)⟩

def fst (J : Thin) : Map (cylinder J) J := ⟨Prod.fst,fun h => h.1⟩
def snd (J : Thin) : Map (cylinder J) Nerve.interval := ⟨Prod.snd,fun h => h.2⟩
def endpoint (J : Thin) (b : Bool) : Map J (cylinder J) := ⟨fun s => (s,b),fun h => ⟨h,id⟩⟩

variable {a b : NerveTest C J K}

def Prism.test (P : Prism a b) : NerveTest C (cylinder J) K where
  app s := P.fill (thenMap s (fst J)) (thenMap s (snd J))
  natural f s := P.natural f (thenMap s (fst J)) (thenMap s (snd J))

theorem path_cylinder (W : Grid C (cylinder J) K) :
    Path (pull (endpoint J false) (same K) W) (pull (endpoint J true) (same K) W) := by
  have vertical (s : J.Obj) : (cylinder J).le (s,false) (s,true) :=
    ⟨J.refl _,fun _ => rfl⟩
  refine .step ⟨fun s i => W.val.act (vertical s) (K.refl i),
    fun s i => W.property (vertical s) i,?_⟩
  intro s t i j h k
  exact (W.val.law ((endpoint J false).mono h) (vertical t) k (K.refl j)).trans
    (W.val.law (vertical s) ((endpoint J true).mono h) (K.refl i) k).symm

theorem prism_path (P : Prism a b) : Path a.recover b.recover := by
  obtain ⟨W,hW,_⟩ := P.test.unique_grid
  have eq (d : Bool) : ofGrid (pull (endpoint J d) (same K) W) =
      (if d = true then b else a) := by
    apply ext
    intro n s
    have e := congrArg (fun F => NerveTest.app F (thenMap s (endpoint J d))) hW
    cases d
    · exact e.trans (P.first s)
    · exact e.trans (P.last s)
  have left : pull (endpoint J false) (same K) W = a.recover :=
    (recover_of _).symm.trans (congrArg recover (eq false))
  have right : pull (endpoint J true) (same K) W = b.recover :=
    (recover_of _).symm.trans (congrArg recover (eq true))
  rw [← left,← right]
  exact path_cylinder _

/-- Zigzags of natural transformations with objectwise weak components
are precisely the equivalence relation generated by simplicial homotopies. -/
theorem homotopic_iff (laws : WeakLaws C) :
    Homotopic a b ↔ Path a.recover b.recover := by
  constructor
  · intro h
    induction h with
    | step p => exact prism_path p
    | rev _ ih => exact .rev ih
    | join _ _ ih jh => exact .join ih jh
  · intro h
    have p := prism_of laws h
    rw [of_recover,of_recover] at p
    exact p

/-- Source as an ordinary simplicial set. -/
def source (J : Thin) : Space 0 where
  pt _ n := Simplex J n
  res _ f s := thenMap (ordinalMap f) s
  ident _ := rfl
  comp _ _ _ _ _ := rfl

/-- The horizontal k-th slice of the actual bisimplicial nerve. -/
def level (C : Relative) (k : Nat) : Space 0 where
  pt _ n := (Rezk.nerve C).pt (k,()) n
  res _ f x := (Rezk.nerve C).res (p := (k,())) (q := (k,())) (Delta.ident k,()) f x
  ident _ := rfl
  comp _ _ _ _ _ := rfl

variable {k : Nat}

def realize (A : Grid C J (ordinal k)) : Hom (source J) (level C k) where
  app s := pull s (same _) A
  nat _ _ _ := rfl

def asTest (f : Hom (source J) (level C k)) : NerveTest C J (ordinal k) where
  app s := f.app (p := ()) s
  natural d s := f.nat (p := ()) (q := ()) () d s

theorem unique_realization (f : Hom (source J) (level C k)) :
    ∃ A : Grid C J (ordinal k), realize A = f ∧
      ∀ B : Grid C J (ordinal k), realize B = f → B = A := by
  obtain ⟨A,h,u⟩ := (asTest f).unique_grid
  refine ⟨A, Hom.ext ?_, fun B e => u B (congrArg asTest e)⟩
  intro p n s
  cases p
  exact congrArg (fun g => NerveTest.app g (n := n) s) h

/-- Restriction of the relative-nerve morphism to one string degree. -/
def levelMap (R : RelFun C D) (k : Nat) : Hom (level C k) (level D k) where
  app t := (Rezk.nerveMap R).app (p := (k,())) t
  nat _ _ _ := rfl

/-- The particular diagram demanded by a test may depend on that test. -/
theorem left_homotopy (R : RelFun C D) (Q : RelFun D C) (laws : WeakLaws C)
    (spans : Spans R Q J (ordinal k)) (f : Hom (source J) (level C k)) :
    Homotopic (asTest f) (asTest ((f.comp (levelMap R k)).comp (levelMap Q k))) := by
  obtain ⟨A,rfl,_⟩ := unique_realization f
  exact prism_of laws (left_paths R Q laws spans A)

theorem right_homotopy (R : RelFun C D) (Q : RelFun D C) (laws : WeakLaws D)
    (chain : NaturalChain (.identity D) (Q.follow R)) (f : Hom (source J) (level D k)) :
    Homotopic (asTest f) (asTest ((f.comp (levelMap Q k)).comp (levelMap R k))) := by
  obtain ⟨A,rfl,_⟩ := unique_realization f
  exact prism_of laws (chain.tests A)

/-- The equivalence relation on maps generated by simplicial homotopies.
No assertion of Kan fibrancy of the relative nerve is used. -/
def testSetoid (C : Relative) (J : Thin) (k : Nat) :
    Setoid (Hom (source J) (level C k)) where
  r f g := Homotopic (asTest f) (asTest g)
  iseqv := ⟨fun f => .step ⟨fun s _ => (asTest f).app s,
    fun a s _ => (asTest f).natural a s, fun _ => rfl, fun _ => rfl⟩,
    .rev,.join⟩

theorem map_respects (R : RelFun C D) (laws : WeakLaws C) (lawsD : WeakLaws D)
    {f g : Hom (source J) (level C k)}
    (h : Homotopic (asTest f) (asTest g)) :
    Homotopic (asTest (f.comp (levelMap R k))) (asTest (g.comp (levelMap R k))) := by
  obtain ⟨A,rfl,_⟩ := unique_realization f
  obtain ⟨B,rfl,_⟩ := unique_realization g
  have p := (homotopic_iff laws).mp h
  change Path (ofGrid A).recover (ofGrid B).recover at p
  rw [recover_of,recover_of] at p
  exact prism_of lawsD (p.sendAlong R)

def postcompose (R : RelFun C D) (laws : WeakLaws C) (lawsD : WeakLaws D) (J : Thin) (k : Nat) :
    Quotient (testSetoid C J k) → Quotient (testSetoid D J k) :=
  Quotient.lift (fun f => Quotient.mk _ (f.comp (levelMap R k)))
    (fun _ _ h => Quotient.sound (map_respects R laws lawsD h))

/-- Bijection on the actual simplicial test classes. Passing from these
classes to arbitrary topological sphere maps is a separate statement. -/
theorem test_equivalence (R : RelFun C D) (Q : RelFun D C)
    (laws : WeakLaws C) (lawsD : WeakLaws D)
    (spans : Spans R Q J (ordinal k)) (chain : NaturalChain (.identity D) (Q.follow R)) :
    Function.Injective (postcompose R laws lawsD J k) ∧
    Function.Surjective (postcompose R laws lawsD J k) := by
  have l : Function.LeftInverse (postcompose Q lawsD laws J k) (postcompose R laws lawsD J k) := by
    intro x
    exact Quotient.inductionOn x fun f => Quotient.sound
      (Homotopic.rev (left_homotopy R Q laws spans f))
  have r : Function.RightInverse (postcompose Q lawsD laws J k) (postcompose R laws lawsD J k) := by
    intro y
    exact Quotient.inductionOn y fun g => Quotient.sound
      (Homotopic.rev (right_homotopy R Q lawsD chain g))
  exact ⟨l.injective,r.surjective⟩

end NerveTest
end WeakUnits.Rezk
