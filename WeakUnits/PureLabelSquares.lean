module
public import WeakUnits.InducingPureMaps
public import WeakUnits.HomotopyChange

@[expose] public section

/-! # Comparison squares on pure nerves and strict positive lifts -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}
open FourNerve
variable {X : Pre (theta 4)}
variable {B : Four.{0}} {W : Pre (siteCat 4)} {w : AtThree.FullLabels B W}
    {Y : Pre (theta 4)} {u : Presents X Z} {t : Presents Y W}
    {p : StrictMap A B} {g : Transform X Y} {r : Transform Z W}

/-- The square on the entire pure nerve commutes in components. -/
def PureSquare (p : StrictMap A B) (r : Transform Z W)
    (v : AtThree.FullLabels A Z) (w : AtThree.FullLabels B W) :=
  (chartSpace A W).cls (v.seq (r.level 0)) =
    (chartSpace A W).cls ((on₄ p).seq w)

/-- Naturality of a change of fibrant presentations up to homotopy. -/
def Over (u : Presents X Z) (t : Presents Y W) (g : Transform X Y) (r : Transform Z W) :=
  Related ((CompleteDiagram.pureMap g).thenMap t.compare) (u.compare.thenMap r)

namespace PureSquare
open Classified
open Pasting (Arrow)

def post (A : Four.{0}) (r : Transform Z W) :
    Map (chartSpace A Z) (chartSpace A W) :=
  ⟨fun {n} q => q.seq (r.level n),fun u _ => Site.NatMap.ext fun _ => (r.val _).natural u _⟩

variable {q : Mor (nerve A) (Positive.restrict (site 4) X)}
    {s : Mor (nerve B) (Positive.restrict (site 4) Y)}

def evaluate (q : Mor (nerve A) (Positive.restrict (site 4) X)) (W : Pre (siteCat 4)) :
    Map ((restrictPure X).maps W) (chartSpace A W) where
  app h := {
    app := by
      rintro (_|x) l
      · cases l
      exact (h.val (some x)).app ((q.val x.val).app l, Arrow.ident _)
    natural := by
      rintro (_|x) (_|y) f l
      · cases l
      · cases f
      · cases l
      exact (congrArg (fun z => (h.val (some x)).app (z, Arrow.ident _))
        (q.natural f.val f.property l)).trans (h.natural f ((q.val y.val).app l,Arrow.ident _)) }
  natural := by
    intro n m d h
    apply Site.NatMap.ext
    rintro (_|x) l
    · cases l
    exact (congrArg (fun z => (h.val (some x)).app (z,d)) ((q.val x.val).natural d l)).trans
      ((h.val (some x)).natural d ((q.val x.val).app l,Arrow.ident _))

theorem positive_iff (k : Outer.CompleteSegal Y) (a : Over u t g r)
    (l : (chartSpace A Z).cls (restricted q u) = (chartSpace A Z).cls v)
    (h : (chartSpace B W).cls (restricted s t) = (chartSpace B W).cls w) :
    PureSquare p r v w ↔
      ((nerve A).maps (Positive.restrict (site 4) Y)).cls
        (q.seq (arrow (site 4) g)).plain =
      ((nerve A).maps (Positive.restrict (site 4) Y)).cls ((onNerve p).seq s).plain := by
  have i : (evaluate q W).app (u.compare.thenMap r).plain =
      (post A r).app (restricted q u) := by
    apply Site.NatMap.ext
    rintro (_|x) b
    · cases b
    rfl
  have j : restricted ((onNerve p).seq s) t = (along (on₄ p) W).app (restricted s t) := by
    apply Site.NatMap.ext
    rintro (_|x) b
    · cases b
    rfl
  have left : (chartSpace A W).cls (restricted (q.seq (arrow (site 4) g)) t) =
      (chartSpace A W).cls (v.seq (r.level 0)) :=
    (congrArg (evaluate q W).components a).trans
      ((congrArg (chartSpace A W).cls i).trans (congrArg (post A r).components l))
  have right := (congrArg (chartSpace A W).cls j).trans
    (congrArg (along (on₄ p) W).components h)
  constructor
  · intro e
    exact (readPure_equiv t k.fibrant (all A) PUnit.unit).one (left.trans (Eq.trans e right.symm))
  intro e
  exact left.symm.trans ((congrArg (readPure t (all A) PUnit.unit).components e).trans right)

end PureSquare

end
end WeakUnits.Theta.Indexed
