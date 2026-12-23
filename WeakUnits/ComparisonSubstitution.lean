module
public import WeakUnits.ComparisonSource

@[expose] public section

/-! # Pulling a comparison on a larger alphabet back to the original word -/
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

structure Substitution where
  target : Source Y
  map : Site.NatMap S.shape target.shape
  hit : target.terms.stop (map.app w.val) ∧ ¬ target.terms.start (map.app w.val)

namespace Substitution
variable {S : Source Y} {w : S.terms.New} (F : S.Substitution w)

abbrev word : F.target.terms.New := ⟨F.map.app w.val,F.hit⟩
abbrev inducedPair := Step.transfer F.map (S.terms.stage w) (F.target.terms.stage F.word)
  (fun _ => factor_image F.map)

abbrev ends := F.inducedPair.endpoints (F.target.ends F.word)

abbrev faces (j : Fin 2) : (space (S.piece w) Y).obj 0 :=
  (PathRestriction.fromFull _ Y).app (F.ends j)

def lowPath (g : (space (F.target.base F.word) Y).obj 1) :
    (space (skeletonOf S.shape) Y).obj 1 where
  val s h := g.val (F.map.app s)
    ⟨h.1,fun u => (h.2 u).elim⟩
  natural f s h := (g.congr _ ((F.target.base F.word).stable f
    (s := F.map.app s) ⟨h.1,fun u => (h.2 u).elim⟩) (F.map.natural f s)).trans (g.natural f _ _)

def Null := ∃ j, Pasting.Homotopic (induced (Term.change F.map w.val))
  (induced (Bar.fix (Term.presentations w.val) j))

theorem pulled (k : Target 2 Y) (c : S.Connected w) (u : F.Null)
    (d : F.target.Prior F.word) (g : (space (F.target.base F.word) Y).obj 1)
    (h : F.target.Input F.word g) :
    ∃ t : (space (S.piece w) Y).obj 1, (∀ j, atEnd t j = F.faces j) ∧
      (select Y (S.globes w).old).app ((select Y (S.roots w)).app t) = F.lowPath g := by
  obtain ⟨b,l,m⟩ := F.target.prior_path F.word k.fibrant.injective d g h
  obtain ⟨j,v⟩ := u
  obtain ⟨i,r⟩ := c
  let a := (PathRestriction.asOld (F.target.join F.word) Y).app b
  have e (t) : (select Y (top (F.target.terms.stage F.word).smaller)).app
      (F.target.ends F.word t) = atEnd a t :=
    congrArg (PathRestriction.asOld (F.target.join F.word) Y).app (l t).symm
  obtain ⟨s⟩ := Acyclic.point (Step.from_factors F.map k v r (S.terms.irrefl w)
    (F.target.terms.irrefl F.word) _ a e)
  obtain ⟨t,ends,base⟩ := Indexed.edge s
  refine ⟨(PathRestriction.fromFull _ Y).app t,
    fun j => congrArg (PathRestriction.fromFull _ Y).app (ends j),?_⟩
  apply Label.ext
  intro x s hs
  have z : (S.boundary w).has s := ⟨hs.1,fun u => (hs.2 u).elim⟩
  have p : (F.target.base F.word).has (F.map.app s) := ⟨hs.1,fun u => (hs.2 u).elim⟩
  exact (Label.at_eq base ⟨s,S.join w s z⟩ z).trans (Label.at_eq m _ p)

end Substitution

end Source


end Term

end
end WeakUnits.Theta.Positive.PureSite
