module
public import WeakUnits.MiddleCoverage

@[expose] public section

/-! # The map to components over a strict parallel pair -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
noncomputable section
namespace CellLevel
variable {n : Nat} (L : CellLevel n) {A : Four.{0}} (Z : Pre (siteCat (n+1)))

/-- Source and target of the top cell on the truncated site. -/
abbrev faces := joint (Z.act (L.rim.sides.face false)) (Z.act (L.rim.sides.face true))

/-- An edge fixes the entire boundary precisely when it fixes both faces. -/
theorem relative_iff {x y : (Z.obj (peak (n+1))).obj 0} :
    Rel (boundaryMap Z) x y ↔ Rel (L.faces Z) x y := by
  constructor
  · intro h
    apply Pasting.Arc.send (Pasting.identity _) h
    intro u g
    have e := g.atEnd 0
    exact ⟨(L.faces Z).app (atEnd u 0),Prod.ext
      (Site.Label.at_eq e _ ((bound _).source (L.rim.sides.face false) (up_low _)))
      (Site.Label.at_eq e _ ((bound _).source (L.rim.sides.face true) (up_low _)))⟩
  intro h
  apply Pasting.Arc.send (Pasting.identity _) h
  intro u g
  have e := g.atEnd 0
  refine ⟨(boundaryMap Z).app (atEnd u 0),L.rim.detects ?_⟩
  intro i
  cases i
  · exact congrArg Prod.fst e
  exact congrArg Prod.snd e

variable (v : NatMap (L.hi.nerve A) (Z.level 0)) (w : L.wall A)

def endpoints (i : Bool) := v.app ((L.rim.coord A).inc (L.side w i))

abbrev target := (L.endpoints Z v w false,L.endpoints Z v w true)

abbrev cellSpace := (fibre (L.faces Z) (L.target Z v w)).toSimp

theorem lies_over (x : (L.layer A).X w) (i : Bool) :
    (Z.act (L.rim.sides.face i)).app (v.app (L.disk ⟨w,x⟩)) = L.endpoints Z v w i :=
  (v.natural _ _).symm.trans (congrArg v.app (L.face ⟨w,x⟩ i))

def vertexOf (x : (L.layer A).X w) : (L.cellSpace Z v w).obj 0 :=
  ⟨v.app (L.disk ⟨w,x⟩), (Prod.ext (L.lies_over Z v w x false)
    (L.lies_over Z v w x true)).trans ((times _ _).constant_zero _).symm⟩

/-- The actual map to components of the fibre at this one boundary. -/
def componentOf (x : (L.layer A).X w) : (L.cellSpace Z v w).components :=
  (L.cellSpace Z v w).cls (L.vertexOf Z v w x)

theorem full_iff :
    L.CoversCells (Z := Z) v ↔ ∀ w, Function.Surjective (L.componentOf Z v w) := by
  constructor
  · intro h w c
    obtain ⟨t,rfl⟩ := Quotient.exists_rep c
    have e : (L.faces Z).app t.val = L.target Z v w :=
      Eq.trans t.property ((times _ _).constant_zero _)
    obtain ⟨x,s⟩ := h w t.val (by
      intro i
      cases i
      · exact congrArg Prod.fst e
      exact congrArg Prod.snd e)
    exact ⟨x,to_fibre ((L.relative_iff Z).mp s.symm)⟩
  intro h w y k
  let t : (L.cellSpace Z v w).obj 0 := ⟨y,
    (Prod.ext (k false) (k true)).trans ((times _ _).constant_zero _).symm⟩
  obtain ⟨x,e⟩ := h w ((L.cellSpace Z v w).cls t)
  exact ⟨x,(L.relative_iff Z).mpr (from_fibre e.symm)⟩

theorem faithful_iff :
    L.Distinguishes (Z := Z) v ↔ ∀ w, Function.Injective (L.componentOf Z v w) := by
  constructor
  · intro h w x y e
    exact h w x y ((L.relative_iff Z).mpr (from_fibre e))
  intro h w x y e
  exact h w (to_fibre ((L.relative_iff Z).mp e))

end CellLevel
end
end WeakUnits.Theta.Indexed
