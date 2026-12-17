module
public import WeakUnits.Segal
public import WeakUnits.Span

@[expose] public section

/-!
# Naturality of the strict component construction

For small Segal diagrams as in §6, a comparison on components of globes
and binary diagrams commuting with the three face maps determines a strict
map on the resulting top operations. This allows boundary transport specified
only on components. An invertible comparison on globe components gives the
two projections of the graph span of §12. No inverse on binary diagrams is
required.
-/

namespace WeakUnits.Segal
open WeakUnits.Fibres WeakUnits.Components WeakUnits.Span
universe u v w

variable {I : Type u} {P : Fin 4 → I → I → I → Prop}
    {U : I → Space.{v}} {V : I → Space.{w}}

/-- The operation is the restriction to the long face of every binary
labelling, with the inputs determined by its two short faces. -/
def Realizes (S : Data U P) (m : Ops (fun a => (U a).π) P) : Prop :=
  ∀ {i a b c} (p : P i a b c) (z : (S.bin p).lab.π),
    m p ((S.bin p).left.map z) ((S.bin p).right.map z) = (S.bin p).out.map z

theorem Data.realization (S : Data U P) :
    ∃ m : Ops (fun a => (U a).π) P,
      Strict (P := P) (Y := fun a => (U a).π) m ∧ Realizes S m := by
  obtain ⟨m,h,k,_⟩ := S.strict
  refine ⟨m,k,?_⟩
  intro i a b c p z
  obtain ⟨t,rfl⟩ := Quotient.exists_rep z
  exact h p (x := (S.bin p).left.val t) (y := (S.bin p).right.val t)
    (z := (S.bin p).out.val t) ⟨t,rfl,rfl,rfl⟩

/-- The same index is used on both sides after pulling back to the
boundaries of the source. No strict product is part of a comparison. -/
structure ComponentComparison (S : Data U P) (T : Data V P) where
  cell : ∀ a, (U a).π → (V a).π
  binary : ∀ {i a b c} (p : P i a b c), (S.bin p).lab.π → (T.bin p).lab.π
  left : ∀ {i a b c} (p : P i a b c) z,
    (T.bin p).left.map (binary p z) = cell a ((S.bin p).left.map z)
  right : ∀ {i a b c} (p : P i a b c) z,
    (T.bin p).right.map (binary p z) = cell b ((S.bin p).right.map z)
  out : ∀ {i a b c} (p : P i a b c) z,
    (T.bin p).out.map (binary p z) = cell c ((S.bin p).out.map z)

variable {S : Data U P} {T : Data V P} (f : ComponentComparison S T)
    {m : Ops (fun a => (U a).π) P} {n : Ops (fun a => (V a).π) P}

theorem ComponentComparison.natural (hm : Realizes S m) (hn : Realizes T n)
    {i a b c} (p : P i a b c) (x : (U a).π) (y : (U b).π) :
    f.cell c (m p x y) = n p (f.cell a x) (f.cell b y) := by
  obtain ⟨z,h⟩ := (S.bij p).2 (x,y)
  have hx : (S.bin p).left.map z = x := congrArg Prod.fst h
  have hy : (S.bin p).right.map z = y := congrArg Prod.snd h
  subst x y
  refine (congrArg (f.cell c) (hm p z)).trans ((f.out p z).symm.trans ?_)
  rw [← f.left p z, ← f.right p z]
  exact (hn p (f.binary p z)).symm

/-- An invertible map on the globe components gives a comparison square
with the identity labellings at the two endpoints. -/
def ComponentComparison.square (inj : ∀ a, Function.Injective (f.cell a))
    (onto : ∀ a, Function.Surjective (f.cell a)) :
    Square (fun a => (U a).π) (fun a => (V a).π) (fun a => (U a).π) (fun a => (V a).π) where
  left _ := id
  right _ := id
  move := f.cell
  left_inj _ := fun _ _ h => h
  left_onto _ x := ⟨x,rfl⟩
  right_inj _ := fun _ _ h => h
  right_onto _ x := ⟨x,rfl⟩
  move_inj := inj
  move_onto := onto

/-- Simultaneously construct the two strict component operations and the
strict operation on their graph over the fixed boundaries. -/
theorem ComponentComparison.graph_span (inj : ∀ a, Function.Injective (f.cell a))
    (onto : ∀ a, Function.Surjective (f.cell a)) :
    let D := f.square inj onto
    ∃ (l : Ops (fun a => (U a).π) P) (r : Ops (fun a => (V a).π) P) (k : Ops D.Graph P),
      Realizes S l ∧ Realizes T r ∧
      Strict (P := P) (Y := fun a => (U a).π) l ∧ Strict (P := P) (Y := fun a => (V a).π) r ∧
      Strict (P := P) (Y := D.Graph) k ∧
      ∀ {i a b c} (p : P i a b c) (x : D.Graph a) (y : D.Graph b),
        D.fst (k p x y) = l p (D.fst x) (D.fst y) ∧
        D.snd (k p x y) = r p (D.snd x) (D.snd y) := by
  intro D
  obtain ⟨l,ls,hl⟩ := S.realization
  obtain ⟨r,rs,hr⟩ := T.realization
  have binary {i a b c} (p : P i a b c) : Nonempty (Square.Binary.{u,v,w,v,w,max v w} D (l p) (r p)) := by
    refine ⟨{
      source := ⟨ULift.{w} (S.bin p).lab.π, fun z => (S.bin p).left.map z.down,
        fun z => (S.bin p).right.map z.down, fun z => (S.bin p).out.map z.down⟩
      target := ⟨ULift.{v} (T.bin p).lab.π, fun z => (T.bin p).left.map z.down,
        fun z => (T.bin p).right.map z.down, fun z => (T.bin p).out.map z.down⟩
      transport := fun z => ⟨f.binary p z.down⟩
      first := fun z => f.left p z.down
      second := fun z => f.right p z.down
      out := fun z => f.out p z.down
      separate := ?_
      labelLeft := ?_
      labelRight := ?_
    }⟩
    · intro z t h k
      exact congrArg ULift.up ((T.bij p).1 (Prod.ext h k))
    · intro x y
      obtain ⟨z,h⟩ := (S.bij p).2 (x,y)
      have hx : (S.bin p).left.map z = x := congrArg Prod.fst h
      have hy : (S.bin p).right.map z = y := congrArg Prod.snd h
      subst x y
      exact ⟨⟨z⟩,rfl,rfl,(hl p z).symm⟩
    · intro x y
      obtain ⟨z,h⟩ := (T.bij p).2 (x,y)
      have hx : (T.bin p).left.map z = x := congrArg Prod.fst h
      have hy : (T.bin p).right.map z = y := congrArg Prod.snd h
      subst x y
      exact ⟨⟨z⟩,rfl,rfl,(hr p z).symm⟩
  obtain ⟨k,ks,hk,_⟩ := D.strict_span (P := P) l r ls binary
  exact ⟨l,r,k,hl,hr,ls,rs,ks,hk⟩

end WeakUnits.Segal
