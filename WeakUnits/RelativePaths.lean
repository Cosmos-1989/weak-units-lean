module
public import WeakUnits.ThetaPasting

@[expose] public section

/-!
# Comparison over the generating edges

In dimension one a family of words closed under proper factors is a
family of walks closed under consecutive subintervals. A labelling on
the finest strings is compatible just on these intervals. There is no
degeneracy in this description of the source. We identify such data with
maps on the corresponding simplicial subobject of the free path nerve.

For targets restricted from fibrant horizontal Segal diagrams, the
extension argument works for every such family. The vertical test uses
the union of the two ends of a cylinder and the cylinder on a prescribed
subobject. This keeps both endpoint labellings fixed.
-/

namespace WeakUnits.Pasting.Graph
variable {G : Graph} {m n : Nat}

def finest (p : Walk G n) : Chain G n := ⟨n,p,Arrow.ident n,rfl,rfl⟩

/-- Closed under subwalks and containing the lower skeleton and generators. -/
structure Words (G : Graph) where
  has : ∀ {n}, Walk G n → Prop
  short : ∀ {n} (p : Walk G n), n ≤ 1 → has p
  part : ∀ {n m} (p : Walk G n), has p → ∀ a (h : a + m ≤ n), has (p.segment a h)

namespace Words
variable (W : Words G)

def allWords (G : Graph) : Words G where
  has _ := True
  short _ _ := trivial
  part _ _ _ _ := trivial

def letters (G : Graph) : Words G where
  has {n} _ := n ≤ 1
  short _ h := h
  part _ h _ e := by omega

def domain : Sub G.nerve where
  has x := W.has (Chain.walk x)
  stable f x h := W.part _ h _ (Nat.le_trans
    (Nat.le_of_eq (f.comp (Chain.cuts x)).endpoint) (f.comp (Chain.cuts x)).last_le)

def stage (k : Nat) : Sub G.nerve where
  has x := W.has (Chain.walk x) ∧ Chain.len x ≤ k
  stable f x h := ⟨W.domain.stable f (x := x) h.1,Nat.le_trans (G.cells.shorter f x) h.2⟩

theorem includeLetters : Below G.generators W.domain := fun x h => W.short (Chain.walk x) h

def step (k : Nat) :
    Attachment (W.stage k) (W.stage (k+1))
      ((length (k+1)).stage k) (full (simplex (k+1))) {p : Walk G (k+1) // W.has p} where
  maps p := chart p.val
  old _ h := ⟨h.1,Nat.le_succ_of_le h.2⟩
  land p f _ := ⟨W.part _ p.property _ (Nat.le_trans (Nat.le_of_eq (Arrow.endpoint f)) (Arrow.last_le f)), Arrow.span_le f⟩
  boundary p f _ := ⟨fun h => h.2, fun e => ⟨W.part _ p.property _ (Nat.le_trans (Nat.le_of_eq (Arrow.endpoint f)) (Arrow.last_le f)),e⟩⟩
  cover := by
    intro m x h b
    have sub (l : Nat) (e : Chain.len x = l) :
        ∃ (p : {p : Walk G l // W.has p}) (f : Arrow m l), True ∧ sectionOf p.val f = x := by
      subst l
      exact ⟨⟨Chain.walk x,h.1⟩,Chain.cuts x,trivial,recover x⟩
    have up : Chain.len x ≤ k+1 := h.2
    have lo : ¬ Chain.len x ≤ k := fun e => b ⟨h.1,e⟩
    exact sub _ (by omega)
  separate := by
    intro m p q f g a b c d e
    obtain ⟨u,v⟩ := (G.cells.step k).separate p.val q.val f g a b c d e
    exact ⟨Subtype.ext u,v⟩

theorem certificate : Segal G.nerve G.generators W.domain := by
  have first : G.generators = W.stage 1 := Sub.ext fun x =>
    ⟨fun h => ⟨W.short (Chain.walk x) h,h⟩,fun h => h.2⟩
  rw [first]
  exact .union (fun n => W.stage (n+1))
    (fun n => .attach (proper_part (n+1) (Nat.succ_pos n)) (W.step (n+1)))
    (fun _ => fun _ h => h.1) (fun x h => ⟨Chain.len x,h,Nat.le_succ _⟩)

variable {Z : Simp}

/-- Data on the finest strings. Each other positive subdivision is
obtained by restricting to a strictly increasing sequence of cuts. -/
structure Labels (Z : Simp) where
  val : ∀ {n} (p : Walk G n), W.has p → Z.obj n
  segment : ∀ {n m} (p : Walk G n) (hp : W.has p) a (h : a + m ≤ n),
    val (p.segment a h) (W.part p hp a h) = Z.act (Arrow.shift a h) (val p hp)

def Labels.extend (s : W.Labels Z) : PartialMap W.domain Z where
  val x h := Z.act (Chain.cuts x) (s.val (Chain.walk x) h)
  natural := by
    intro k m f x h
    let u := f.comp (Chain.cuts x)
    let e := Nat.le_trans (Nat.le_of_eq u.endpoint) u.last_le
    change Z.act u.norm (s.val ((Chain.walk x).segment u.first e) _) =
      Z.act f (Z.act (Chain.cuts x) (s.val (Chain.walk x) h))
    rw [s.segment _ h,Z.comp,u.factor,Z.comp]

theorem segment_shift (p : Walk G n) (a : Nat) (h : a + m ≤ n) :
    restrict (Arrow.shift a h) (finest p) = finest (p.segment a h) := by
  apply Chain.ext
  · change a + m - (a + 0) = m
    omega
  · intro i hi hj
    exact p.vertex_congr (by rfl)
  · intro i hi hj
    exact p.edge_congr (by rfl)
  · intro i hi
    change a + i - (a + 0) = i
    omega

def read (s : PartialMap W.domain Z) : W.Labels Z where
  val p h := s.val (finest p) h
  segment := by
    intro n m p hp a h
    have aux (x y : Chain G m) (hx : W.domain.has x) (hy : W.domain.has y) (e : x = y) :
        s.val x hx = s.val y hy := by subst y; rfl
    exact (aux _ _ _ (W.domain.stable (Arrow.shift a h) (x := finest p) hp) (segment_shift p a h).symm).trans
      (s.natural (Arrow.shift a h) (finest p) hp)

theorem read_extend (s : W.Labels Z) : W.read (s.extend W) = s := by
  cases s
  simp only [read,Labels.extend,finest,Z.ident]

theorem extend_read (s : PartialMap W.domain Z) : (W.read s).extend W = s := by
  apply PartialMap.ext
  intro m x h
  have aux (y : Chain G m) (hy : W.domain.has y) (e : y = x) :
      s.val y hy = s.val x h := by subst y; rfl
  exact (s.natural (Chain.cuts x) (finest (Chain.walk x)) h).symm.trans
    (aux _ _ (recover x))

end Words
end WeakUnits.Pasting.Graph

namespace WeakUnits.Pasting

variable {X Y : Simp} {U V : Sub Y} {A : Sub X} {T : Diagram}

def joinSub (U V : Sub Y) : Sub Y where
  has x := U.has x ∨ V.has x
  stable f _ := Or.imp (U.stable f) (V.stable f)

/-- Compatible families on two parameter subobjects can be glued pointwise. -/
theorem glue_parameters (a : PartialMap A (T.power U)) (b : PartialMap A (T.power V))
    (agree : ∀ {m n} (x : X.obj m) (hx : A.has x) (y : Y.obj n) (u : U.has y) (v : V.has y),
      PartialMap.val (a.val x hx) y u = PartialMap.val (b.val x hx) y v) :
    ∃ c : PartialMap A (T.power (joinSub U V)),
      c.post (T.test (U := U) (V := joinSub U V) (fun _ h => Or.inl h)) = a ∧
      c.post (T.test (U := V) (V := joinSub U V) (fun _ h => Or.inr h)) = b := by
  classical
  let val {m n} (x : X.obj m) (hx : A.has x) (y : Y.obj n) (h : (joinSub U V).has y) :=
    if t : U.has y then PartialMap.val (a.val x hx) y t
    else PartialMap.val (b.val x hx) y (Or.resolve_left h t)
  have left {m n} (x : X.obj m) (hx : A.has x) (y : Y.obj n) (h : U.has y) :
      val x hx y (.inl h) = PartialMap.val (a.val x hx) y h := dite_eq_left h
  have right {m n} (x : X.obj m) (hx : A.has x) (y : Y.obj n) (h : V.has y) :
      val x hx y (.inr h) = PartialMap.val (b.val x hx) y h := by
    by_cases t : U.has y
    · exact (left x hx y t).trans (agree x hx y t h)
    · exact dite_eq_right t
  let atX {m} (x : X.obj m) (hx : A.has x) : PartialMap (joinSub U V) (T.obj m) :=
    { val := val x hx
      natural := by
        intro k n f y h
        rcases h with u | v
        · exact (left x hx _ (U.stable f u)).trans
            (((a.val x hx).natural f y u).trans (congrArg ((T.obj m).act f) (left x hx y u).symm))
        · exact (right x hx _ (V.stable f v)).trans
            (((b.val x hx).natural f y v).trans (congrArg ((T.obj m).act f) (right x hx y v).symm)) }
  refine ⟨⟨atX,?_⟩,PartialMap.ext (fun x hx => PartialMap.ext (left x hx)),
    PartialMap.ext (fun x hx => PartialMap.ext (right x hx))⟩
  intro k m f x hx
  apply PartialMap.ext
  intro n y h
  rcases h with u | v
  · exact (left _ _ y u).trans ((val_eq (a.natural f x hx) y u).trans
      (congrArg ((T.act f).app) (left x hx y u).symm))
  · exact (right _ _ y v).trans ((val_eq (b.natural f x hx) y v).trans
      (congrArg ((T.act f).app) (right x hx y v).symm))

namespace Parameter

def cylinder (Y : Simp) : Simp where
  obj n := Y.obj n × Arrow n 1
  act f y := (Y.act f y.1, f.comp y.2)
  ident y := Prod.ext (Y.ident y.1) rfl
  comp f g y := Prod.ext (Y.comp f g y.1) rfl

def tube (V : Sub Y) : Sub (cylinder Y) where
  has y := V.has y.1
  stable f _ h := V.stable f h

def ends (V : Sub Y) : Sub (cylinder Y) where
  has {n} y := V.has y.1 ∧ ∃ i, y.2 = Cylinder.const i n
  stable f y h := by
    obtain ⟨a,i,e⟩ := h
    exact ⟨V.stable f a,i,congrArg (Arrow.comp f) e⟩

theorem inside (V : Sub Y) : Below (ends V) (tube V) := fun _ h => h.1
theorem side (u : Below U V) : Below (tube U) (tube V) := fun _ h => u _ h
theorem edge (u : Below U V) : Below (ends U) (ends V) := fun _ h => ⟨u _ h.1,h.2⟩

end Parameter
end WeakUnits.Pasting

namespace WeakUnits.Pasting.Graph.Words
open Parameter
variable {G : Graph} (W : Words G) {Y : Simp} {U V : Sub Y}

theorem mapping (T : Diagram) (fib : LiftsRetracts T) (loc : Local T) (u : Below U V) :
    Lifts (T.test u) W.includeLetters :=
  W.certificate.lifting (verticalTests T (Cylinder.of_retracts fib) loc) (Vertical.test u)

/-- The space of paths on W with prescribed generator path and fixed
endpoints lifts against every vertical inclusion. Over V there are two
endpoint maps b and a path a on the letters. The path c is already
specified over U, including its values on every composite in W. -/
theorem relative_paths (T : Diagram) (fib : LiftsRetracts T) (loc : Local T) (u : Below U V)
    (a : PartialMap G.generators (T.power (tube V)))
    (b : PartialMap W.domain (T.power (ends V)))
    (c : PartialMap W.domain (T.power (tube U)))
    (ab : a.post (T.test (inside V)) = b.restr W.includeLetters)
    (ac : a.post (T.test (side u)) = c.restr W.includeLetters)
    (bc : b.post (T.test (edge u)) = c.post (T.test (inside U))) :
    ∃ s : PartialMap W.domain (T.power (tube V)),
      s.restr W.includeLetters = a ∧
      s.post (T.test (inside V)) = b ∧ s.post (T.test (side u)) = c := by
  obtain ⟨d,db,dc⟩ := glue_parameters (T := T) b c
    (fun x hx y hv hu => val_eq (val_eq bc x hx) y ⟨hu,hv.2⟩)
  have j : Below (joinSub (ends V) (tube U)) (tube V) :=
    fun y h => Or.elim h (inside V y) (side u y)
  have eq : a.post (T.test j) = d.restr W.includeLetters := by
    apply PartialMap.ext
    intro m x h
    apply PartialMap.ext
    intro n y hy
    rcases hy with e|t
    · exact (val_eq (val_eq ab x h) y e).trans
        (val_eq (val_eq db x (W.includeLetters x h)) y e).symm
    · exact (val_eq (val_eq ac x h) y t).trans
        (val_eq (val_eq dc x (W.includeLetters x h)) y t).symm
  obtain ⟨s,sa,sd⟩ := W.mapping T fib loc j a d eq
  refine ⟨s,sa,?_,?_⟩
  · refine Eq.trans ?_ db
    rw [← sd]
    rfl
  · refine Eq.trans ?_ dc
    rw [← sd]
    rfl

end WeakUnits.Pasting.Graph.Words
