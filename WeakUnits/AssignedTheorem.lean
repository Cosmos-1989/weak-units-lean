module
public import WeakUnits.AssignedPairs

@[expose] public section

/-! # The fixed-boundary lemma on Θ in every positive dimension

The output is a strict Segal presheaf of sets. Both faces of each
top cell are computed by restriction along the two actual globe maps.
-/
namespace WeakUnits.Theta
open Site Collapse
open Pasting (TrivialFibration KanFibration KanObject)
variable {n : Nat} {N : SetPre (theta n)} {T : Pre (theta (n+1))}

theorem assigned_zero (a : Transform N.const (T.pull (Reduction.top n).i))
    (k : (topRim n).ZeroFibres T) :
    (Support.thetaSystem (n+1)).GlobularZero (assigned a) := by
  let f : Transform (N.pull (Reduction.top n).r).const T := (Reduction.top n).extend a
  constructor
  · intro x g
    rcases low_or_top _ _ g with l|rfl
    · exact (height _).low_truncated f l
    exact (topRim n).top_truncated f k
  intro x y u h g l m
  exact (height _).low_inj f (low_face h g l) m

noncomputable def assignedMap (a : Transform N.const (T.pull (Reduction.top n).i)) :
    Transform (assigned a) T :=
  (height (n+1)).forget ((Reduction.top n).extend a)

structure AssignedConclusion (a : Transform N.const (T.pull (Reduction.top n).i)) : Prop where
  segal : (Support.thetaSystem (n+1)).Segal (assigned a)
  fibrant : ∀ x, KanObject ((assigned a).obj x)
  fibration : ∀ x, KanFibration (((height (n+1)).unit T).val x)
  weak : ∀ x, TrivialFibration ((assigned a).toPi.val x)
  contraction : ∀ x, Nonempty (Pasting.Contraction ((assigned a).toPi.val x))
  strict : StrictSegal (Support.thetaSystem (n+1)) (assigned a).pi
  cells : ∀ p : TopPair N, Function.Injective (TopPair.realize a p) ∧
    ∀ t, ∃ c, TopPair.realize a p c = t
  values : ∀ (p : TopPair N) e, (TopPair.labelled p a).side e = (a.val _).app (m := 0) (p.side e)

/-- The two arrows of the span are the quotient and the forgetful map.
The map to the discrete nerve has pointwise contractible fibres. -/
theorem assigned_boundary (a : Transform N.const (T.pull (Reduction.top n).i))
    (s : StrictSegal (Support.thetaSystem n) N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) (k : (topRim n).ZeroFibres T) :
    AssignedConclusion a := by
  have l := assigned_segal a s f
  obtain ⟨t,r⟩ := (assigned_zero a k).strict l
  let g : Transform (N.pull (Reduction.top n).r).const T := (Reduction.top n).extend a
  exact ⟨l,fun x => ((height _).fibrant_diagram g f.injective x).2.2.2.2.2,
    (height _).unit_fibration f.injective,fun x {_ _ _} i => t x i,
    fun x => TrivialFibration.contracts (t x),r,TopPair.bijection a,
    fun p => TopPair.labelled_side p a⟩

/-- The Θ₄ case with the actual three-dimensional restriction
and an explicit bijection on each fixed-boundary set of cells. -/
theorem four_cells {B : SetPre (theta 3)} {X : Pre (theta 4)}
    (a : Transform B.const (X.pull (Reduction.top 3).i))
    (s : StrictSegal (Support.thetaSystem 3) B)
    (f : SegalFibrant (Support.thetaSystem 4) X) (k : (topRim 3).ZeroFibres X) :
    ∃ (D : SetPre (theta 4)) (j : SetIso B (D.pull (Reduction.top 3).i))
      (q : Transform (assigned a) D.const) (_ : Transform (assigned a) X),
      StrictSegal (Support.thetaSystem 4) D ∧
      (∀ x, TrivialFibration (q.val x)) ∧
      ∀ p : TopPair B,
        ∃ b : ((topRim 3).fibre X (TopPair.labelled p a)).components → TopPair.Cells D j p,
          Function.Injective b ∧ ∀ t, ∃ c, b c = t := by
  have h := assigned_boundary a s f k
  exact ⟨(assigned a).pi,assignedLower a,(assigned a).toPi,assignedMap a,
    h.strict,h.weak,fun p => ⟨_,h.cells p⟩⟩

end WeakUnits.Theta
