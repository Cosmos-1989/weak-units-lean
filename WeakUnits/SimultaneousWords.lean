module
public import WeakUnits.SubstitutionSeed

@[expose] public section

/-! # Simultaneous induction over words in different alphabets -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

open Pasting.Arc (atEnd Joins)
open Pasting.Fillers (Acyclic)
open Bar
variable {Y : Pre (siteCat n)}

namespace Source
variable (S : Source Y) (w : S.terms.New)

namespace Substitution
variable {S : Source Y} {w : S.terms.New} (F : S.Substitution w)

structure Names : Prop where
  presentations : Naming F.map w.val
  endpoints : S.ends w = F.ends

theorem descend (h : F.Names) (r : S.Ready w) : F.target.Ready F.word := by
  intro g u L W
  have e : (F.inducedPair).Excision :=
    h.presentations.excision (fun _ => factor_image F.map)
  have k : PathRestriction.All (select Y (top (S.terms.stage w).smaller)) F.ends :=
    h.endpoints ▸ (show PathRestriction.All (select Y (top (S.terms.stage w).smaller))
      (S.ends w) from r)
  exact e.paths _ _ u (k (F.inducedPair.oldPath g) (F.inducedPair.match_ends _ _ u)) W

end Substitution

/-- A common well-founded bound across all source alphabets. The
    order only compares the factors of a separated or padded word
    to the original word. It need not rank the padded word lower. -/
structure Scale (Y : Pre (siteCat n)) where
  index : Type
  lt : index → index → Prop
  wf : WellFounded lt
  weight : (S : Source Y) → S.terms.New → index
  eligible : (S : Source Y) → S.terms.New → Prop

namespace Scale
variable (M : Scale Y)

def smaller (b : M.index) (T : Source Y) (v : T.terms.New) :=
  ∀ a, T.terms.order.factor a v → M.eligible T a ∧ M.lt (M.weight T a) b

inductive Rule (M : Scale Y) : (S : Source Y) → S.terms.New → Prop where
  | simple {S : Source Y} {w : S.terms.New} (k : Contracts (Term.presentations w.val)) :
      Rule M S w
  | padded {S : Source Y} {w : S.terms.New} (c : S.Connected w)
      (F : S.Substitution w) (d : F.Padding)
      (old : M.smaller (M.weight S w) S w)
      (new : M.smaller (M.weight S w) F.target F.word) : Rule M S w
  | separated {T : Source Y} {v : T.terms.New}
      (G : T.Substitution v) (g : G.Names) (c : T.Connected v)
      (F : T.Substitution v) (d : F.Padding)
      (old : M.smaller (M.weight G.target G.word) T v)
      (new : M.smaller (M.weight G.target G.word) F.target F.word) : Rule M G.target G.word

variable (k : Target 2 Y) (step : ∀ T v, M.eligible T v → M.Rule T v)
include k step

theorem all (b : M.index) : ∀ T v, M.eligible T v → M.weight T v = b → T.Ready v := by
  induction b using M.wf.induction with
  | h b ih =>
    intro T v h eq
    subst b
    have prior (S w) (u : M.smaller (M.weight T v) S w) : S.Prior w :=
      fun a f => ih _ (u a f).2 _ _ (u a f).1 rfl
    cases step T v h with
    | simple c =>
      intro g m L W
      exact (T.terms.stage v).path_contraction _ _ m k.fibrant c W
    | padded c F d old new =>
      exact T.terms.inductive_step T.maps k v c (prior _ _ old)
        (F.seed d k c (prior _ _ new))
    | @separated A u G g c F d old new =>
      exact G.descend g (A.terms.inductive_step A.maps k u c (prior _ _ old)
        (F.seed d k c (prior _ _ new)))

theorem relative (h : ∀ v, M.eligible S v) : S.Relative :=
  S.terms.induction S.maps k.fibrant.injective (fun v => M.all k step _ S v (h v) rfl)

end Scale

end Source


end Term

end
end WeakUnits.Theta.Positive.PureSite
