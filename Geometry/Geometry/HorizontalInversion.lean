module
public import Geometry.UnderlyingQuasicategory
public import Geometry.WalkingParameter
public import WeakUnits.CoherentInversion

@[expose] public section

/-! # Vertical weak equivalences act by isomorphisms on the horizontal homotopy category -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace Underlying
variable {m n k : ℕ} {X Y Z : Space.{1} 1}
open Large (simplex delta)
open Large (encode decode)
open Rezk.Kan.CSS (row)
open MG.Inner (horn)
variable {i : Fin (n+1)} {K L : SSet.{1}} {A B : Diagram.{1}}

open SimplicialHo (interval arc bitIso)
open SSet.HomotopyCategory (homMk)

def coherentMap (w : Tamsamani.Hom CSS.walking X) : interval ⟶ Ho.horizontal X where
  app p := ↾fun x => w.app (p := (p.unop.len,())) (k := 0) x.down
  naturality p q a := by
    apply ConcreteCategory.hom_ext
    intro x
    exact w.nat (p := (q.unop.len,())) (q := (p.unop.len,())) (delta a.unop,()) (Delta.ident 0)
      x.down

theorem iso_of_edge {x y x' y' : K _⦋0⦌} {e : K.Edge x y} {e' : K.Edge x' y'}
    (t : e.edge = e'.edge) (d : IsIso (homMk e)) : IsIso (homMk e') := by
  have a := e.src_eq.symm.trans ((congrArg (K.δ 1) t).trans e'.src_eq)
  have b := e.tgt_eq.symm.trans ((congrArg (K.δ 0) t).trans e'.tgt_eq)
  subst x' y'
  rwa [← SSet.Edge.ext t]

theorem weak_iso (d : CSS.Complete X) {x y : (Ho.horizontal X) _⦋0⦌}
    (e : (Ho.horizontal X).Edge x y) (h : MG.Weak X e.edge) :
    IsIso (homMk e) := by
  obtain ⟨w,r⟩ := (MG.Universal.coherent_iff d).mpr h
  have t : ((arc 0 1).map (coherentMap w)).edge = e.edge := by
    refine Eq.trans ?_ r
    apply congrArg (w.app (p := (1,())) (k := 0))
    funext j
    fin_cases j <;> rfl
  apply iso_of_edge t
  rw [← SSet.mapHomotopyCategory_map_homMk]
  exact ((SSet.mapHomotopyCategory (coherentMap w)).mapIso (bitIso 0 1)).isIso_hom

end Underlying
end
end WeakUnits.Geometry.Bisimplicial
