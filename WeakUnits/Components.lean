module
public import Std

@[expose] public section

/-!
# Components of labelled grids

For a simplicial set, components depend only on vertices and the existence of
edges. Degenerate edges supply reflexivity. For grids with a discrete lower
skeleton, a compatible labelling consists of a lower labelling and finitely
many top labels in its prescribed fibres. Components can be taken separately
in the latter. No uniform bound on lengths of zigzags is assumed.
-/

namespace WeakUnits.Components
universe u v w

/-- The existence of an edge is sufficient. Parallel edges may be forgotten. -/
structure Graph (A : Type u) where
  edge : A → A → Prop
  deg : ∀ a, edge a a

variable {A : Type u} {D : Type v}

/-- Unoriented reachability. -/
inductive Path (G : Graph A) : A → A → Prop
  | step {a b} : G.edge a b → Path G a b
  | rev {a b} : Path G a b → Path G b a
  | concat {a b c} : Path G a b → Path G b c → Path G a c

def classes (G : Graph A) : Setoid A :=
  ⟨Path G,fun a => .step (G.deg a),.rev,.concat⟩

abbrev Pi (G : Graph A) := Quotient (classes G)

theorem Path.map {G : Graph A} {H : Graph D} {a b}
    (f : A → D) (h : ∀ a b, G.edge a b → H.edge (f a) (f b))
    (p : Path G a b) : Path H (f a) (f b) := by
  induction p with
  | step e => exact .step (h _ _ e)
  | rev _ ih => exact .rev ih
  | concat _ _ ih jh => exact .concat ih jh

variable {I : Type v} {X : I → Type u} (G : ∀ i, Graph (X i))

/-- Product graph, including its simultaneous edges. -/
def grid : Graph (∀ i, X i) where
  edge f g := ∀ i, (G i).edge (f i) (g i)
  deg f i := (G i).deg (f i)

private def replace [DecidableEq I] (f : ∀ i, X i) (i : I) (x : X i) (j : I) : X j :=
  if h : i = j then h ▸ x else f j

theorem grid_path (indices : List I) (full : ∀ i, i ∈ indices) (f g : ∀ i, X i) :
    Path (grid G) f g ↔ ∀ i, Path (G i) (f i) (g i) := by
  classical
  constructor
  · intro p i
    exact Path.map (G := grid G) (H := G i) (fun k => k i) (fun _ _ e => e i) p
  · intro p
    suffices move : ∀ (is : List I) (a : ∀ i, X i),
        (∀ i, Path (G i) (a i) (g i)) → (∀ i, i ∉ is → a i = g i) → Path (grid G) a g by
      exact move indices f p (fun i h => False.elim (h (full i)))
    intro is
    induction is with
    | nil =>
      intro a _ done
      have : a = g := funext fun i => done i (by simp)
      exact this ▸ Path.step ((grid G).deg a)
    | cons i is ih =>
      intro a h done
      let k := replace a i
      have start : k (a i) = a := by
        funext j
        by_cases e : i = j
        · subst j; simp [k,replace]
        · simp [k,replace,e]
      have first : Path (grid G) (k (a i)) (k (g i)) := by
        apply Path.map k _ (h i)
        intro x y e j
        by_cases eq : i = j
        · subst j; simpa [k,replace] using e
        · simpa [k,replace,eq] using (G j).deg (a j)
      rw [start] at first
      apply first.concat
      apply ih
      · intro j
        by_cases e : i = j
        · subst j; simpa [k,replace] using (Path.step ((G i).deg (g i)))
        · simpa [k,replace,e] using h j
      · intro j hj
        by_cases e : i = j
        · subst j; simp [k,replace]
        · simpa [k,replace,e] using done j (by simp [Ne.symm e,hj])

/-- Comparison from components of grids to compatible tuples of components. -/
def restrict : Pi (grid G) → ∀ i, Pi (G i) :=
  Quotient.lift (fun a i => Quotient.mk (classes (G i)) (a i))
    (fun _ _ p => funext fun i => Quotient.sound (Path.map (G := grid G) (H := G i) (fun k => k i) (fun _ _ h => h i) p))

theorem grid_bijection (indices : List I) (full : ∀ i, i ∈ indices) :
    Function.Injective (restrict G) ∧ Function.Surjective (restrict G) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ f =>
    induction y using Quotient.inductionOn with | _ g =>
    intro e
    exact Quotient.sound ((grid_path G indices full f g).mpr fun i =>
      Quotient.exact (congrFun e i))
  · intro a
    obtain ⟨f,q⟩ := Classical.skolem.mp (fun i => Quotient.exists_rep (a i))
    exact ⟨Quotient.mk _ f,funext q⟩

/-- A dependent union across a discrete base of boundary labels. -/
inductive Vertical : (Sigma X) → (Sigma X) → Prop
  | edge {i} {x y : X i} : (G i).edge x y → Vertical ⟨i,x⟩ ⟨i,y⟩

def total : Graph (Sigma X) where
  edge := Vertical G
  deg a := .edge ((G a.1).deg _)

def split : Pi (total G) → Σ i, Pi (G i) :=
  Quotient.lift (fun x => ⟨x.1,Quotient.mk (classes (G x.1)) x.2⟩) (by
    intro a b h
    change Path _ _ _ at h
    induction h with
    | step e =>
      cases e with
      | edge e => exact congrArg (Sigma.mk _) (Quotient.sound (Path.step e))
    | rev _ ih => exact ih.symm
    | concat _ _ ih jh => exact ih.trans jh)

def pack : (Σ i, Pi (G i)) → Pi (total G) :=
  fun ⟨i,q⟩ => Quotient.lift (fun x => Quotient.mk (classes (total G)) ⟨i,x⟩)
    (fun _ _ p => Quotient.sound (Path.map (Sigma.mk i) (fun _ _ e => Vertical.edge e) p)) q

theorem fibre_first : Function.LeftInverse (pack G) (split G) ∧
    Function.RightInverse (pack G) (split G) := by
  constructor
  · intro a
    induction a using Quotient.inductionOn with | _ x => rfl
  · rintro ⟨i,q⟩
    induction q using Quotient.inductionOn with | _ x => rfl

/-- A single edge changing the base can erase the distinction of boundaries. -/
theorem moving_boundary :
    let H : Graph Bool := ⟨fun _ _ => True,fun _ => trivial⟩
    Quotient.mk (classes H) true = Quotient.mk (classes H) false ∧
    ¬ ∃ f : Pi H → Bool, ∀ x, f (Quotient.mk (classes H) x) = x := by
  intro H
  have e : Quotient.mk (classes H) true = Quotient.mk (classes H) false :=
    Quotient.sound (Path.step trivial)
  refine ⟨e,?_⟩
  rintro ⟨f,h⟩
  have bad := (h true).symm.trans ((congrArg f e).trans (h false))
  contradiction

end WeakUnits.Components
