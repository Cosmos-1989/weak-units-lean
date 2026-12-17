module
public import WeakUnits.TamsamaniFibres

@[expose] public section

/-!
# Lifting for the left leg of the Tamsamani comparison

Use the simplicial boundary lifting formulation of contractible components.
At dimension zero the hypothesis concerns the actual space X, independently
of H and D. In higher dimensions it is imposed recursively on the strict
tuple fibres E_m, including all outer levels, whose geometric properties in
the paper come from fibrancy, the Segal equivalences and top truncation.
Under this hypothesis H → jD has the right lifting property against every
simplicial boundary inclusion objectwise. The proof uses vertical simplices
in all degrees, with the boundary represented by every nonsurjective operator.
The comparison with model-categorical hypotheses remains external.
-/

namespace WeakUnits.Tamsamani
open WeakUnits.Components
universe u v
variable {n m k l t : Nat} {p : Shape n}

def Miss (d : Delta k l) : Prop := ∃ i, ∀ j, d.app j ≠ i

theorem Miss.pre {d : Delta k l} (h : Miss d) (s : Delta t k) : Miss (s.comp d) := by
  obtain ⟨i,e⟩ := h
  exact ⟨i,fun j => e _⟩

/-- Restrict only the space coordinate. -/
def vertical (X : Space n) (s : Delta k l) (x : X.pt p l) :=
  X.res (Op.ident p) s x

/-- A simplicial boundary in a component c, including the empty boundary
of a vertex. The equation for the projection is over a discrete base. -/
structure Boundary (X : Space n) (p : Shape n) (c : Pc X p) (l : Nat) where
  face : ∀ {k} (d : Delta k l), Miss d → X.pt p k
  comm : ∀ {t k} (s : Delta t k) (d : Delta k l) (h : Miss d),
    vertical X s (face d h) = face (s.comp d) (h.pre s)
  fixed : ∀ {k} (d : Delta k l) (h : Miss d), cls X (atVertex X 0 (face d h)) = c

/-- Lifting against every ∂Δ[l] → Δ[l] for the map to π₀. -/
def Fills (X : Space n) (p : Shape n) : Prop :=
  ∀ (c : Pc X p) (l : Nat) (b : Boundary X p c l),
    ∃ x : X.pt p l, cls X (atVertex X 0 x) = c ∧
      ∀ {k} (d : Delta k l) (h : Miss d), vertical X d x = b.face d h

/-- All iterated tuple fibres in dimension zero have contractible
components, expressed as a filling condition on simplicial sets. -/
def FibreCondition {n : Nat} : Space.{u} n → Prop :=
  Nat.rec (motive := fun i => Space.{u} i → Prop) (fun X => ∀ p, Fills X p)
    (fun _ recF X => ∀ m (a : Tuple X m), recF (fibre X a)) n

/-- Embed one component summand at a fixed horizontal shape. -/
structure Summand {r : Nat} (A : Space.{u} r) (q : Shape r) (X : Space.{v} n) (p : Shape n) where
  app : ∀ {k}, A.pt q k → X.pt p k
  inj : ∀ k, Function.Injective (@app k)
  natural : ∀ {k l} (s : Delta k l) (z : A.pt q l),
    vertical X s (app z) = app (vertical A s z)
  onClass : Pc A q → Pc X p
  compare : ∀ {k} (z : A.pt q k),
    (projection X).app (app z) = onClass ((projection A).app z)
  cover : ∀ c {k} (x : X.pt p k), (projection X).app x = onClass c →
    ∃ z : A.pt q k, app z = x ∧ (projection A).app z = c

theorem Summand.transfer {r : Nat} {A : Space r} {q : Shape r} {X : Space n}
    (S : Summand A q X p) (f : Fills A q) (c : Pc A q) (l : Nat)
    (b : Boundary X p (S.onClass c) l) :
    ∃ x : X.pt p l, (projection X).app x = S.onClass c ∧
      ∀ {k} (d : Delta k l) (h : Miss d), vertical X d x = b.face d h := by
  let g {k} (d : Delta k l) (h : Miss d) :=
    Classical.choose (S.cover c _ (b.fixed d h))
  have spec {k} (d : Delta k l) (h : Miss d) :
      S.app (g d h) = b.face d h ∧ (projection A).app (g d h) = c :=
    Classical.choose_spec (S.cover c _ (b.fixed d h))
  let a : Boundary A q c l := {
    face := g
    fixed := fun d h => (spec d h).2
    comm := by
      intro t k s d h
      apply S.inj
      rw [← S.natural,(spec d h).1,(spec _ _).1,b.comm]
  }
  obtain ⟨z,hz,h⟩ := f c l a
  refine ⟨S.app z,(S.compare z).trans (congrArg S.onClass hz),?_⟩
  intro k d hd
  exact (S.natural d z).trans ((congrArg S.app (h d hd)).trans (spec d hd).1)

/-- At dimension zero H is all of X. -/
theorem zero_good (X : Space 0) : Globular X := by
  intro _ _ _ _ _ _ _ e
  exact False.elim e

theorem zero_fills (X : Space 0) (p : Shape 0) (f : Fills X p) : Fills (H X) p := by
  let F := lift (zero_good X) (Hom.id X)
  let G := inclusion X
  have leftinv : Function.LeftInverse (pcMap G p) (pcMap F p) := by
    intro c
    induction c using Quotient.inductionOn with | _ => rfl
  have rightinv : Function.RightInverse (pcMap G p) (pcMap F p) := by
    intro c
    induction c using Quotient.inductionOn with | _ => rfl
  let S : Summand X p (H X) p := {
    app := F.app
    inj := fun _ _ _ e => congrArg Subtype.val e
    natural := fun _ _ => rfl
    onClass := pcMap F p
    compare := fun _ => rfl
    cover := by
      intro c k x h
      exact ⟨x.val,rfl,(congrArg (pcMap G p) h).trans (leftinv c)⟩
  }
  intro c l
  rw [← rightinv c]
  exact S.transfer f _ _

variable {W : Space (n+1)} {a : Tuple W m}

theorem packDAt_inj (a : Tuple W m) (p : Shape n) :
    Function.Injective (packDAt a p) := by
  intro c d h
  have e : (Sigma.mk a c : Σ b : Tuple W m, Pc (H (fibre W b)) p) = ⟨a,d⟩ :=
    (D_coproduct W m p).2.injective h
  exact eq_of_heq (Sigma.mk.inj e).2

theorem tuple_cover (c : Pc (H (fibre W a)) p) (x : (H W).pt (cons m p) k)
    (e : (left W).app x = packDAt a p c) :
    ∃ z : (H (fibre W a)).pt p k, assemble a z = x ∧ (left (fibre W a)).app z = c := by
  have cover : ∃ w, packH W w = x := ⟨unpack W x,rfl⟩
  obtain ⟨⟨b,z⟩,eq⟩ := cover
  change assemble b z = x at eq
  subst x
  rw [left_assemble] at e
  have eq : (Sigma.mk b ((left (fibre W b)).app z) :
      Σ j : Tuple W m, Pc (H (fibre W j)) p) = ⟨a,c⟩ := (D_coproduct W m p).2.injective e
  have h := congrArg Sigma.fst eq
  change b = a at h
  subst b
  exact ⟨z,rfl,packDAt_inj a p e⟩

def tupleSummand (a : Tuple W m) (p : Shape n) :
    Summand (H (fibre W a)) p (H W) (cons m p) where
  app := assemble a
  inj k _ _ e := Subtype.ext (Subtype.ext (congrArg (fun z : (H W).pt (cons m p) k => z.val) e))
  natural _ _ := rfl
  onClass := packDAt a p
  compare := left_assemble
  cover := fun c {_} x h => tuple_cover c x h

/-- Objectwise boundary lifting for the left leg, in all horizontal
multidegrees and arbitrary dimension. -/
theorem left_lifting (X : Space n) (h : FibreCondition X) :
    ∀ p, Fills (H X) p := by
  induction n with
  | zero => exact fun p => zero_fills X p (h p)
  | succ n ih =>
    rintro ⟨m,p⟩ c l
    have cover : ∃ w, packD X m p w = c :=
      ⟨unpackD X m p c,(D_coproduct X m p).1 c⟩
    obtain ⟨⟨a,z⟩,e⟩ := cover
    subst c
    exact (tupleSummand a p).transfer (ih _ (h m a) p) z l

end WeakUnits.Tamsamani
