module
public import WeakUnits.EnrichedGridComparison

@[expose] public section

/-! # Contracting the diagonal of diagrams with parameterized arrows -/

namespace WeakUnits.Rezk.Kan.Enriched
open Tamsamani Transfer
open MG (Chain column read ordinary Ids)
open MG.Axis
open Ordinary (Relative RelFun)
open CutMaps.Nerve (ordinal)
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {m n k l : Nat}
  {K : Space.{1} 0} {Z : Space.{1} 1}
open MG (Axis edge obj family withParam block rewire rewire_natural change Intervals endAt)

def stretch (M : Theta.Pre C → Prop) (K : Space.{1} 0) (d : Axis) :
    Hom (prod (MG.block hor 1) (family (both M) K)) (family (both M) K) where
  app x := (rewire x.2.1 d x.1,x.2.2)
  nat b s x := Prod.ext (rewire_natural (send (operator M s) x.2.1) d x.1 b.1) rfl

theorem stretch_path (d : Axis) (w : Intervals Z) (a : Hom (family (both M) K) Z) :
    Homotopic (MG.endAt ((stretch M K d).comp a) 0) (MG.endAt ((stretch M K d).comp a) 1) := by
  apply MG.change w
  intro x j
  exact ⟨a.app x,congrArg (cls Z)
    (a.nat (show Op edge obj from (Delta.drop 1,())) (Delta.ident 0) x)⟩

theorem diagonal_path (w : Intervals Z) (a : Hom (family (both M) K) Z) :
    Homotopic a ((withParam (diagonal M) K).comp ((withParam (sectionMap M) K).comp a)) :=
  (stretch_path ver w a).symm.trans (stretch_path hor w a)

theorem reflect (w : Intervals Z) {a b : Hom (family (both M) K) Z}
    (h : Homotopic ((withParam (sectionMap M) K).comp a) ((withParam (sectionMap M) K).comp b)) :
    Homotopic a b :=
  (diagonal_path w a).trans ((h.pre _).trans (diagonal_path w b).symm)

abbrev params (M : Theta.Pre C → Prop) (K : Space.{1} 0) := MG.over (grids M) K

def roots (M : Theta.Pre C → Prop) (K : Space.{1} 0) :
    Hom (family (strings M) K) (layer (params M K) 0) :=
  ⟨fun x => (column (Theta.Positive.Parameters.ids M _) x.1 0,x.2),fun _ _ _ => rfl⟩

theorem compat (c : MG.Comparison Z) (a : Hom (family (marked M) K) Z) :
    (withParam (sectionMap M) K).comp (c.across (T := params M K) a) =
    (withParam (includeStrings M) K).comp a := by
  have e := congrArg (Hom.comp (roots M K)) (c.start (T := params M K) a)
  apply Hom.ext
  intro p k x
  exact (congrArg (fun t => (c.across (T := params M K) a).app
    (column (Theta.Positive.Parameters.ids M _) x.1 _,t))
    (K.ident (p := ()) x.2).symm).trans ((app_eq e x).trans
      (congrArg (fun t => a.app (column (Theta.Positive.Parameters.ids M _) x.1 _,t))
        (K.ident (p := ()) x.2)))

end
end WeakUnits.Rezk.Kan.Enriched
