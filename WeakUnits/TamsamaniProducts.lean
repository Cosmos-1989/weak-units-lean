module
public import WeakUnits.TamsamaniLifting

@[expose] public section

/-!
# Products and globularity of the construction in §15

H preserves all products. D preserves finite products, without a uniform
bound on the number of edges needed to connect two vertices. Both product
maps are induced by the projections and commute with every operator.
-/

namespace WeakUnits.Tamsamani
open WeakUnits.Components
universe u v

variable {n m k : Nat} {p : Shape n} {I : Type v} (A : I → Space.{u} n)

def product : Space n where
  pt q l := ∀ i, (A i).pt q l
  res b s x := fun i => (A i).res b s (x i)
  ident x := funext fun i => (A i).ident (x i)
  comp b c s t x := funext fun i => (A i).comp b c s t (x i)

def proj (i : I) : Hom (product A) (A i) := ⟨fun x => x i,fun _ _ _ => rfl⟩

def tupleH : Hom (H (product A)) (product (fun i => H (A i))) where
  app x i := (mapH (proj A i)).app x
  nat b s x := funext fun i => (mapH (proj A i)).nat b s x

def joinH : Hom (product (fun i => H (A i))) (H (product A)) where
  app x := ⟨fun i => (x i).val,by
    intro q l a b e s t
    exact funext fun i => (x i).property a b e s t⟩
  nat _ _ _ := rfl

theorem H_products : (tupleH A).comp (joinH A) = Hom.id _ ∧
    (joinH A).comp (tupleH A) = Hom.id _ := ⟨rfl,rfl⟩

def tupleD : Hom (D (product A)) (product (fun i => D (A i))) where
  app x i := (mapD (proj A i)).app x
  nat b s x := funext fun i => (mapD (proj A i)).nat b s x

theorem edge_tuple {a b : ∀ i, (H (A i)).pt p 0}
    (h : ∀ i, (edges (H (A i)) p).edge (a i) (b i)) :
    (edges (H (product A)) p).edge ((joinH A).app (p := p) (k := 0) a)
      ((joinH A).app (p := p) (k := 0) b) := by
  have w : ∀ i, ∃ z : (H (A i)).pt p 1,
      atVertex (H (A i)) 0 z = a i ∧ atVertex (H (A i)) 1 z = b i := h
  obtain ⟨z,hz⟩ := Classical.skolem.mp w
  refine ⟨(joinH A).app (p := p) (k := 1) z,?_,?_⟩
  · exact congrArg (fun x => (joinH A).app (p := p) (k := 0) x)
      (funext fun i => (hz i).1)
  · exact congrArg (fun x => (joinH A).app (p := p) (k := 0) x)
      (funext fun i => (hz i).2)

/-- Finite products include the empty product. The map in this theorem
is a natural transformation of the entire multisimplicial spaces. -/
theorem D_products (indices : List I) (full : ∀ i, i ∈ indices) (p : Shape n) (k : Nat) :
    Function.Injective ((tupleD A).app (p := p) (k := k)) ∧
    Function.Surjective ((tupleD A).app (p := p) (k := k)) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    intro eq
    have conn : Path (grid (fun i => edges (H (A i)) p))
        ((tupleH A).app a) ((tupleH A).app b) := by
      apply (grid_path _ indices full _ _).mpr
      intro i
      exact Quotient.exact (congrFun eq i)
    exact Quotient.sound (Path.map (G := grid (fun i => edges (H (A i)) p))
      (H := edges (H (product A)) p) (fun z => (joinH A).app (p := p) (k := 0) z)
      (fun _ _ e => edge_tuple A e) conn)
  · intro a
    have w : ∀ i, ∃ x : (H (A i)).pt p 0, cls (H (A i)) x = a i :=
      fun i => Quotient.exists_rep (a i)
    obtain ⟨x,hx⟩ := Classical.skolem.mp w
    exact ⟨cls (H (product A)) ((joinH A).app (p := p) (k := 0) x),funext hx⟩

/-! ## Discrete zero layers -/

variable {X : Space.{u} (n+1)}

/-- Degenerate a vertex to the outer zero layer. -/
def constantAt (X : Space (n+1)) (p : Shape n) (k : Nat)
    (x : X.pt (zero (n+1)) 0) : X.pt (cons 0 p) k :=
  X.res (Op.drop (cons 0 p)) (Delta.drop k) x

theorem outer_discrete (g : Globular X) (p : Shape n) (k : Nat) :
    Function.Injective (constantAt X p k) ∧ Function.Surjective (constantAt X p k) := by
  let r := fun z : X.pt (cons 0 p) k =>
    X.res (Op.first (cons 0 p)) (Delta.point 0) z
  have h : Function.LeftInverse r (constantAt X p k) := by
    intro x
    unfold r constantAt
    rw [X.comp,Op.comp_drop,Delta.comp_drop,
      ← Op.to_zero (Op.ident (zero (n+1))), ← Delta.to_zero (Delta.ident 0), X.ident]
  refine ⟨h.injective,fun x => ⟨r x,?_⟩⟩
  unfold constantAt r
  rw [X.comp]
  refine Eq.trans ?_ (X.ident x)
  apply g
  exact ⟨Delta.ext (fun _ => by change (_ : Fin (0+1)) = _; omega), Or.inl rfl⟩

/-- An outer degree-zero tuple has exactly one simplex in every inner
multidegree of its strict fibre. -/
theorem fibre_zero (X : Space (n+1)) (a : Tuple X 0) (p : Shape n) (k : Nat) :
    ∃ z : (fibre X a).pt p k, ∀ w, w = z := by
  let x := X.res (join (Delta.ident 0) (Op.drop p)) (Delta.drop k) (a 0)
  have eq (i : Fin (0+1)) : join (Delta.point i) (Op.ident p) = Op.ident (cons 0 p) :=
    Prod.ext (Delta.ext fun _ => by change (_ : Fin (0+1)) = _; omega) rfl
  have h : Over X a x := by
    intro i
    rw [eq,X.ident,show i = 0 by omega]
  refine ⟨⟨x,h⟩,?_⟩
  intro w
  have e := w.property 0
  rw [eq,X.ident] at e
  exact Subtype.ext e

end WeakUnits.Tamsamani

namespace WeakUnits.Tamsamani
universe u v
variable {n : Nat}

/-- Evaluation at an outer simplicial degree. -/
def layer (X : Space (n+1)) (m : Nat) : Space n where
  pt p k := X.pt (cons m p) k
  res b s x := X.res (join (Delta.ident m) b) s x
  ident x := X.ident x
  comp b c s t x := X.comp (join (Delta.ident m) b) (join (Delta.ident m) c) s t x

/-- The recursive degree-zero condition, with canonical degeneracies from
the object vertices, imposed in every layer. -/
def ZeroLayers : {n : Nat} → Space.{u} n → Prop
  | 0, _ => True
  | n+1, X => (∀ p k, Function.Surjective (constantAt X p k)) ∧
    ∀ m, ZeroLayers (n := n) (layer X m)

/-- The global operator equation used in H is equivalent to the usual
recursive discreteness of the zero layers. -/
theorem zero_layers (X : Space n) : ZeroLayers X ↔ Globular X := by
  induction n with
  | zero => exact ⟨fun _ => zero_good X,fun _ => trivial⟩
  | succ n ih =>
    constructor
    · intro h
      rintro ⟨m,p⟩ k x ⟨d,q⟩ l ⟨a,b⟩ ⟨c,f⟩ e s t
      change a = c ∧ (d = 0 ∨ Op.Agree b f) at e
      obtain ⟨rfl,hd | hi⟩ := e
      · subst d
        let z := X.res (join a (Op.ident p)) (Delta.ident k) x
        obtain ⟨v,hv⟩ := h.1 p k z
        have eq (u : Op q p) (r : Delta l k) :
            X.res (join a u) r x = constantAt X q l v := by
          have r1 := congrArg (X.res (join (Delta.ident 0) u) r) hv.symm
          unfold z constantAt at r1
          rw [X.comp,X.comp,Op.comp_drop,Delta.comp_drop] at r1
          change X.res (join a (Op.comp u (Op.ident p))) r x = _ at r1
          rw [Op.comp_id] at r1
          exact r1
        exact (eq b s).trans (eq f t).symm
      · have hg : Globular (layer X m) := (ih (layer X m)).mp (h.2 m)
        have hh := @hg p k x q l b f hi s t
        change X.res (join (Delta.ident m) b) s x = X.res (join (Delta.ident m) f) t x at hh
        have ee := congrArg (X.res (join a (Op.ident q)) (Delta.ident l)) hh
        rw [X.comp,X.comp] at ee
        change X.res (join a (Op.comp (Op.ident q) b)) s x =
          X.res (join a (Op.comp (Op.ident q) f)) t x at ee
        rw [Op.id_comp,Op.id_comp] at ee
        exact ee
    · intro g
      refine ⟨fun p k => (outer_discrete g p k).2,fun m => (ih (layer X m)).mpr ?_⟩
      intro p k x q l a b e s t
      exact g x (join (Delta.ident m) a) (join (Delta.ident m) b) ⟨rfl,Or.inr e⟩ s t

/-- Factorization for every source satisfying the Tamsamani zero-layer
condition. This part does not use the Segal maps of the source. -/
theorem factor_discrete {X : Space.{u} n} {Y : Space.{v} n} (h : ZeroLayers X) (f : Hom X Y) :
    ∃ l : Hom X (H Y), l.comp (inclusion Y) = f ∧
      ∀ k : Hom X (H Y), k.comp (inclusion Y) = f → k = l :=
  factorization ((zero_layers X).mp h) f

end WeakUnits.Tamsamani
