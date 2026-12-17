module

public import WeakUnits.Relative
public import WeakUnits.Obstruction

@[expose] public section

/-!
# Varying obstruction diagrams and the extension fibration

Fix a connected graph of presentations. A simplex of the mapping
groupoid consists of diagrams and the invertible changes of diagrams
between its vertices. The space over that simplex records cones, arrows
of their cone points, and all naturality and composition equations.
Connectedness gives the *unique* lifted simplex with prescribed cones at
each vertex. This proves positive boundary lifting and transport of a
single lift along an edge, even when some fibres are empty.
-/

namespace WeakUnits.Relative
open WeakUnits.Obstruction
open WeakUnits.CutMaps (thenMap map_eq)

/-- A single connected indexing graph and a groupoid of paths.
Edges can be parallel by replacing a graph by its incidence graph. -/
structure Site where
  V : Type
  edge : V → V → Prop
  base : V
  connected : Connected edge base
  K : Groupoid

namespace Site

variable (S : Site)

/-- Simplices of the nerve of the groupoid of diagrams. All pairs of
vertices may be used since all arrows are invertible. -/
structure Diagrams (n : Nat) where
  node : Fin (n+1) → Diagram S.edge S.K
  arrow : ∀ i j, Diagram.Homotopy (node i) (node j)
  unit : ∀ i v, (arrow i i).atVertex v = S.K.one _
  comp : ∀ i j k v, S.K.mul ((arrow i j).atVertex v) ((arrow j k).atVertex v) =
    (arrow i k).atVertex v

variable {S} {n k : Nat}

def Diagrams.pull (d : S.Diagrams n) (a : Op k n) : S.Diagrams k where
  node i := d.node (a.app i)
  arrow i j := d.arrow (a.app i) (a.app j)
  unit i := d.unit (a.app i)
  comp i j l := d.comp (a.app i) (a.app j) (a.app l)

/-- A map of cones lying over a change of diagrams. -/
def Over (d : S.Diagrams n) {i j} (s : (d.node i).Cone) (t : (d.node j).Cone)
    (a : S.K.Hom s.point t.point) : Prop :=
  ∀ v, S.K.mul a (t.leg v) = S.K.mul (s.leg v) ((d.arrow i j).atVertex v)

theorem unique_over (d : S.Diagrams n) {i j} (s : (d.node i).Cone) (t : (d.node j).Cone) :
    ∃ a, Over d s t a ∧ ∀ b, Over d s t b → b = a :=
  (d.node j).unique_comparison S.connected ((d.arrow i j).change s) t

theorem over_eq {d : S.Diagrams n} {i j} {s : (d.node i).Cone} {t : (d.node j).Cone}
    {a b} (ha : Over d s t a) (hb : Over d s t b) : a = b := by
  obtain ⟨_,_,h⟩ := unique_over d s t
  exact (h _ ha).trans (h _ hb).symm

/-- A coherent lift of the full simplex. -/
structure Cones (d : S.Diagrams n) where
  node : ∀ i, (d.node i).Cone
  arrow : ∀ i j, S.K.Hom (node i).point (node j).point
  over : ∀ i j, Over d (node i) (node j) (arrow i j)
  unit : ∀ i, arrow i i = S.K.one _
  comp : ∀ i j k, S.K.mul (arrow i j) (arrow j k) = arrow i k

def Cones.pull {d : S.Diagrams n} (c : Cones d) (a : Op k n) : Cones (d.pull a) where
  node i := c.node (a.app i)
  arrow i j := c.arrow (a.app i) (a.app j)
  over i j := c.over (a.app i) (a.app j)
  unit i := c.unit (a.app i)
  comp i j l := c.comp (a.app i) (a.app j) (a.app l)

/-- Lift with any prescribed family of cone vertices. -/
noncomputable def fill (d : S.Diagrams n) (s : ∀ i, (d.node i).Cone) : Cones d := by
  let f (i j) := (unique_over d (s i) (s j)).choose
  have h (i j) : Over d (s i) (s j) (f i j) := (unique_over d (s i) (s j)).choose_spec.1
  refine ⟨s,f,h,?_,?_⟩
  · intro i
    apply over_eq (h i i)
    intro v
    rw [S.K.unitL,d.unit,S.K.unitR]
  · intro i j k
    refine over_eq ?_ (h i k)
    intro v
    rw [S.K.assoc, h j k, ← S.K.assoc, h i j, S.K.assoc, d.comp]

theorem cone_eq {d : S.Diagrams n} {s t : Cones d}
    (h : ∀ i, s.node i = t.node i) : s = t := by
  cases s with
  | mk x f a b c =>
    cases t with
    | mk y g e u p =>
      have hxy : x = y := funext h
      subst y
      have hfg : f = g := funext fun i => funext fun j => over_eq (a i j) (e i j)
      subst g
      rfl

/-- The total nerve of cones over diagrams. -/
abbrev Total (S : Site) (n) := Σ d : S.Diagrams n, Cones d

def pull (a : Op k n) (z : S.Total n) : S.Total k :=
  ⟨z.1.pull a,z.2.pull a⟩

def nerve (S : Site) : Space where
  obj := S.Total
  pull := pull
  unit _ := rfl
  comp _ _ _ := rfl

/-- Equality is detected on all vertices once the base simplex is fixed. -/
theorem joint {x y : S.Total n} (e : x.1 = y.1)
    (h : ∀ i, pull (vertex i) x = pull (vertex i) y) : x = y := by
  obtain ⟨d,s⟩ := x
  obtain ⟨d',t⟩ := y
  change d = d' at e
  subst d'
  apply congrArg (fun k => (⟨d,k⟩ : S.Total n))
  apply cone_eq
  intro i
  have a : (s.pull (vertex i)) = (t.pull (vertex i)) :=
    (Sigma.mk.inj (h i)).2 |> eq_of_heq
  exact congrArg (fun z => z.node 0) a

theorem fill_vertex (d : S.Diagrams n) (s : ∀ i, (d.node i).Cone) (i)
    (x : S.Total 0) (e : x.1 = d.pull (vertex i))
    (h : (e ▸ x.2 : Cones (d.pull (vertex i))).node 0 = s i) :
    pull (vertex i) (⟨d, fill d s⟩ : S.Total n) = x := by
  obtain ⟨d',t⟩ := x
  change d' = _ at e
  subst d'
  apply congrArg (fun k => (⟨d.pull (vertex i),k⟩ : S.Total 0))
  apply cone_eq
  intro j
  have e : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst j
  exact h.symm

/-- Lift an arbitrary diagram change with prescribed initial cone. -/
theorem lift_edge (d : S.Diagrams 1) (x : S.Total 0) (e : x.1 = d.pull (vertex 0)) :
    ∃ z : S.Total 1, z.1 = d ∧ pull (vertex 0) z = x := by
  let s₀ : (d.node 0).Cone := (e ▸ x.2 : Cones (d.pull (vertex 0))).node 0
  let s (i : Fin 2) : (d.node i).Cone :=
    if h : i = 0 then h.symm ▸ s₀ else (d.arrow 0 i).change s₀
  refine ⟨⟨d,fill d s⟩,rfl,fill_vertex d s 0 x e ?_⟩
  change s₀ = s 0
  simp [s]

/-- Every vertex lies in the boundary in positive dimensions. -/
theorem vertex_proper (i : Fin (n+2)) : Proper (vertex i) := by
  have aux (x : Fin (n+2)) : ∃ y, x ≠ y := by
    by_cases h : x = 0
    · exact ⟨⟨1,by omega⟩,by subst x; intro t; exact (by decide : (0:Nat) ≠ 1) (congrArg Fin.val t)⟩
    · exact ⟨0,h⟩
  obtain ⟨j,h⟩ := aux i
  exact ⟨j,fun _ => h⟩

/-- Relative lifting in every positive degree, including all degenerate
simplices in the given boundary map. -/
theorem positive (d : S.Diagrams (n+1)) (b : Boundary S.nerve (n+1))
    (matchFace : ∀ {k} (a : Op k (n+1)) (h : Proper a),
      (show S.Total k from b.atFace a h).1 = d.pull a) :
    ∃ z : S.Total (n+1), z.1 = d ∧ Fills b z := by
  let x (i : Fin (n+2)) : S.Total 0 := b.atFace (vertex i) (vertex_proper i)
  have e (i) : (x i).1 = d.pull (vertex i) := matchFace _ _
  let v (i) : (d.node i).Cone := ((e i) ▸ (x i).2 : Cones (d.pull (vertex i))).node 0
  let z : S.Total (n+1) := ⟨d,fill d v⟩
  refine ⟨z,rfl,?_⟩
  intro k a h
  apply joint (matchFace a h).symm
  intro j
  have lifted : pull (thenMap (vertex j) a) z = b.atFace (thenMap (vertex j) a) (h.pre _) := by
    exact fill_vertex d v _ (x (a.app j)) (e _) rfl
  exact lifted.trans (b.natural a h (vertex j)).symm

/-- A cone on a single diagram is precisely the extra datum for lifting
a vertex in the diagram nerve. -/
theorem lift_zero (d : S.Diagrams 0) (h : Nonempty (d.node 0).Cone) :
    ∃ z : S.Total 0, z.1 = d := by
  obtain ⟨x⟩ := h
  exact ⟨⟨d,fill d (fun i => (d.arrow 0 i).change x)⟩,rfl⟩

end Site

open WeakUnits.CutMaps
open WeakUnits.Padding

namespace Vanishing

variable {V : Type} {A : V → V → Prop} {G : Groupoid} {X Y : Thin}

/-- Flatness of a groupoid diagram on a thin indexing category. -/
def Flat (D : Diagram Y.le G) : Prop :=
  ∀ {i j k} (p : Y.le i j) (q : Y.le j k),
    G.mul (D.edge p) (D.edge q) = D.edge (Y.trans p q)

def along (D : Diagram Y.le G) (f : Map X Y) : Diagram X.le G :=
  reindex f.app f.mono D

/-- Comparisons of order maps induce changes of diagrams, and hence
preserve existence of a cone in both directions. -/
theorem invariant (D : Diagram Y.le G) (flat : Flat D) {f g : Map X Y}
    (zig : Zigzag f g) : Nonempty (along D f).Cone ↔ Nonempty (along D g).Cone := by
  induction zig with
  | up cmp =>
    apply Diagram.change_iff (D := along D _) (D' := along D _)
    exact ⟨fun i => D.edge (cmp i),fun e => (flat _ _).trans (flat _ _).symm⟩
  | reverse _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh

theorem along_constant (D : Diagram Y.le G) (flat : Flat D) (x : Y.Obj) :
    Nonempty (along D (constant X x)).Cone := by
  let e := D.edge (Y.refl x)
  have ee : G.mul e e = e := flat (Y.refl x) (Y.refl x)
  exact ⟨⟨D.obj x,fun _ => e,fun _ => ee⟩⟩

/-- Source edges can collapse to identities under the projection to flags.
The larger-space diagram need not itself have trivial monodromy. -/
theorem flag_cone {B W : Type} (F : Frame B W) (D : Diagram (flags (target F)).le G)
    (flat : Flat D) (f : V → (flags (source F)).Obj)
    (map : ∀ {i j}, A i j → (flags (source F)).le (f i) (f j)) :
    Nonempty (reindex f map (along D (onFlags (midpoint F)))).Cone := by
  obtain ⟨c⟩ := (invariant D flat (null_flag_map F)).mpr (along_constant D flat _)
  exact ⟨⟨c.point,fun i => c.leg (f i),fun e => c.commute (map e)⟩⟩

end Vanishing

namespace Site

variable {S : Site}

/-- Geometric alternatives in the obstruction calculation. The last two
allow the original diagram to agree with the restricted one by an
invertible comparison, rather than requiring literal equality. -/
inductive Reduction (Q : Diagram S.edge S.K) : Prop where
  | thin (h : ∀ x y, Subsingleton (S.K.Hom x y))
  | terminal (t : S.V) (endAt : ∀ i, S.edge i t)
      (flat : ∀ {i j} (e : S.edge i j),
        S.K.mul (Q.edge e) (Q.edge (endAt j)) = Q.edge (endAt i))
  | slices {B W : Type} (F : Frame B W)
      (D : Diagram (Arrow F) S.K) (flat : Padded.Flat D)
      (f : S.V → Cut F) (map : ∀ {i j}, S.edge i j → Flag F (f i) (f j))
      (change : Diagram.Homotopy Q (reindex f map (Padded.restrict D)))
  | flags {B W : Type} (F : Frame B W)
      (D : Diagram (CutMaps.flags (target F)).le S.K) (flat : Vanishing.Flat D)
      (f : S.V → (CutMaps.flags (source F)).Obj)
      (map : ∀ {i j}, S.edge i j → (CutMaps.flags (source F)).le (f i) (f j))
      (change : Diagram.Homotopy Q
        (reindex f map (Vanishing.along D (onFlags (midpoint F)))))

theorem Reduction.vanish {Q : Diagram S.edge S.K} (r : Reduction (S := S) Q) :
    Q.Contractible := by
  cases r with
  | thin h => exact Q.thin_target S.connected h
  | terminal t term flat =>
    refine ⟨⟨⟨Q.obj t,fun i => S.K.rev (Q.edge (term i)),?_⟩⟩,
      Q.unique_comparison S.connected⟩
    intro i j e
    have h := congrArg (fun f => S.K.mul (S.K.rev (Q.edge (term i)))
      (S.K.mul f (S.K.rev (Q.edge (term j))))) (flat e)
    rw [S.K.assoc (Q.edge e),S.K.revR,S.K.unitR,← S.K.assoc,S.K.revL,S.K.unitL] at h
    exact h
  | slices F D flat f map change =>
    exact factorization D flat f map S.connected Q change
  | flags F D flat f map change =>
    exact ⟨(Diagram.change_iff change).mpr (Vanishing.flag_cone F D flat f map),
      Q.unique_comparison S.connected⟩

end Site

variable {W : Type} {I : Order W}

/-- Obstruction data on a tower. Only compatible lower choices
require a diagram. The graph of the matching map is used so no value on an
incompatible tuple has to be supplied. -/
structure Obstructions (I : Order W) where
  site : W → Site
  graph : ∀ w {n}, Previous I (fun v => (site v).Total n) w → (site w).Diagrams n → Prop
  single : ∀ w {n} (s : Previous I (fun v => (site v).Total n) w) d e,
    graph w s d → graph w s e → d = e
  definedOn : ∀ w {n} (s : Previous I (fun v => (site v).Total n) w),
    (∀ v (e : I.factor v w), graph v (below s e) (s v e).1) → ∃ d, graph w s d
  natural : ∀ w {k n} (a : Op k n) (s : Previous I (fun v => (site v).Total n) w) d,
    graph w s d → graph w (fun v h => Site.pull a (s v h)) (d.pull a)

namespace Obstructions

variable (O : Obstructions I)

/-- At the next word, choose a cone on the assigned obstruction diagram. -/
def stages : Tower I where
  cell w := (O.site w).nerve
  allow w {_} s x := O.graph w s x.1
  stable {w _ _} a {s x} h := O.natural w a s x.1 h

theorem edges (w) : O.stages.EdgeLift w := by
  intro p z h
  obtain ⟨d,hd⟩ := O.definedOn w p.val p.good
  have e := O.single _ _ _ _ h (O.natural w (vertex 0) p.val d hd)
  obtain ⟨t,ht,hz⟩ := Site.lift_edge d z e
  exact ⟨t,(congrArg (O.graph w p.val) ht).mpr hd,hz⟩

theorem positives (w) : O.stages.PositiveLift w := by
  intro n s b face
  obtain ⟨d,hd⟩ := O.definedOn w s.val s.good
  obtain ⟨z,hz,hb⟩ := Site.positive d b
    (fun a e => O.single _ _ _ _ (face a e) (O.natural w a s.val d hd))
  exact ⟨z,(congrArg (O.graph w s.val) hz).mpr hd,hb⟩

/-- Substitution data consist of strictly smaller auxiliary terms and
a reduction of the obstruction evaluated at one lower labelling obtained
from those terms. No lift, cone, or global extension is included. -/
structure PaddingData where
  needed : W → Family I
  decreases : ∀ w v, (needed w).has v → I.earlier v w
  projected : ∀ w, O.stages.Section (needed w) 0 →
    ∃ (s : O.stages.Section (factors I w) 0) (d : (O.site w).Diagrams 0),
      O.graph w s.val d ∧ Site.Reduction (S := O.site w) (d.node 0)

theorem comparison (h : O.PaddingData) :
    (∀ D : Family I, Acyclic (O.stages.solutions D)) ∧
    (∀ C D : Family I, ∀ incl : ∀ w, C.has w → D.has w, O.stages.RelativeLift incl) := by
  refine O.stages.simultaneous ⟨h.needed,h.decreases,?_⟩ O.edges O.positives
  intro w t
  obtain ⟨s,d,hd,reduce⟩ := h.projected w t
  obtain ⟨z,hz⟩ := Site.lift_zero d reduce.vanish.1
  exact ⟨s,z,(congrArg (O.graph w s.val) hz).mpr hd⟩

end Obstructions
end WeakUnits.Relative
