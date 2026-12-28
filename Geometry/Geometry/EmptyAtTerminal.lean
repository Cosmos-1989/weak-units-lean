module
public import Geometry.UnaugmentedDiagrams

@[expose] public section

/-! # A trivial inclusion preserves the empty value at the formal terminal object -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive
variable {W : Wide I} {R S : Target (Index J) (Augmented.cat W)}
    {T : J ⥤ PositiveDiagram W}

def EmptyAt (R : Target (Index J) (Augmented.cat W)) : Prop :=
  ∀ a n, ((R.obj a).obj none).obj n → False

theorem empty_source (f : Change R (extend T)) : EmptyAt R :=
  fun a _ z => Empty.elim (((f.val a).val none).app z)

theorem empty_target (i : Change R S) (h : EmptyAt R)
    (w : ∀ x t, Pasting.KanTest ((i.val x).val t)) : EmptyAt S := by
  intro x n s
  let K := Pasting.discrete Empty
  have r : Pasting.KanObject K := Pasting.discrete_kan Empty
  obtain ⟨g,_⟩ := w x none r
  let p : (Pasting.functions ((R.obj x).obj none) K).obj 0 :=
    ⟨fun t => (h x _ t.1).elim,fun _ t => (h x _ t.1).elim⟩
  exact Empty.elim ((g.app p).app (s,Pasting.Arrow.drop n))

def liftValue (h : EmptyAt R) (q : restrictIndex R ⟶ T) (a : J) :
    Transform (R.obj a) ((extend T).obj a) where
  val
    | none => ⟨fun s => (h a _ s).elim,fun _ s => (h a _ s).elim⟩
    | some x => (readPositiveMap (q.app a)).val x
  natural := by
    rintro (_|x) (_|y) n f s
    · exact (h a _ s).elim
    · cases f
    · exact (h a _ s).elim
    exact (readPositiveMap (q.app a)).natural f.val f.property s

def liftAway (h : EmptyAt R) (q : restrictIndex R ⟶ T) : Change R (extend T) where
  val := liftValue (J := J) h q
  natural := by
    rintro a b (_|t) n i s
    · exact (h b _ s).elim
    exact congrArg (fun u : (restrictIndex R).obj b ⟶ T.obj a =>
      ((readPositiveMap u).val t).app (m := n) s) (q.naturality i)

theorem restrict_lift (h : EmptyAt R) (q : restrictIndex R ⟶ T) :
    onSite (liftAway h q) = q :=
  NatTrans.ext (funext fun _ => (positiveHom _ _).symm.injective (Mor.ext fun _ _ _ => rfl))

end
end WeakUnits.Geometry.Sites.Diagrams
