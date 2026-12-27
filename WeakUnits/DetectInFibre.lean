module
public import WeakUnits.ClassifiedGlobes

@[expose] public section

/-! # Equivalence of names detected on a fixed fibre -/

namespace WeakUnits.Theta.Indexed.Classified
open Site Ordinary Cells Cells.Native Cells.Native.FourNerve
open Positive Positive.PureSite
open Pasting (Simp Map SimpIso HEquiv)
open Pasting.Arc (fibre Rel to_fibre from_fibre)
noncomputable section
variable {K L P Q : Simp} {I : Type} {R : I → I → Prop} {n : Nat}

/-- The relation on the names is exactly equality of components of
their images in the fibre. Distinct names may denote equivalent cells. -/
structure Detects (R : I → I → Prop) (p : Map K L) (z : L.obj 0) (v : I → K.obj 0) : Prop where
  over : ∀ i, p.app (v i) = z
  iff_rel : ∀ i j, R i j ↔ Rel p (v i) (v j)

namespace Detects
variable {p : Map K L} {z : L.obj 0} {v : I → K.obj 0}

abbrev atFibre (c : Detects R p z v) (i : I) : (fibre p z).toSimp.obj 0 :=
  ⟨v i,(c.over i).trans (L.constant_zero _).symm⟩

theorem of_map {f : Map P (fibre p z).toSimp} (h : HEquiv f)
    {u : I → P.obj 0} (k : ∀ i j, R i j ↔ P.cls (u i) = P.cls (u j))
    (e : ∀ i, (f.app (u i)).val = v i) : Detects R p z v where
  over i := (congrArg p.app (e i).symm).trans
    (Eq.trans (f.app (u i)).property (L.constant_zero _))
  iff_rel i j := by
    rw [k,← e,← e]
    exact ⟨fun a => from_fibre (congrArg f.components a),fun a => h.one (to_fibre a)⟩

theorem send {q : Map P Q} {t : Q.obj 0} {u : I → P.obj 0} (c : Detects R p z v)
    {f : Map (fibre p z).toSimp (fibre q t).toSimp} (h : HEquiv f)
    (b : ∀ i, (f.app (c.atFibre i)).val = u i) : Detects R q t u :=
  of_map (u := c.atFibre) h
    (fun i j => (c.iff_rel i j).trans ⟨fun h => to_fibre (v := c.atFibre i) (w := c.atFibre j) h,from_fibre⟩) b

end Detects

variable {C : Cat} {S : Support C} {x z w : C.Obj} {X Y : Pre C}
    {r : GlobeFaces S z w} {e : Bool → (X.obj z).obj 0} {v : I → (X.obj w).obj 0}

abbrev detectPair (R : I → I → Prop) (r : GlobeFaces S z w) (X : Pre C)
    (e : Bool → (X.obj z).obj 0) (v : I → (X.obj w).obj 0) :=
  Detects R (pair r X) (e false,e true) v

theorem detectPair_iff (r : GlobeFaces S z w) {b : (space (S.proper w) X).obj 0}
    (a : ∀ i, b.val _ (side r i) = e i) :
    detectPair R r X e v ↔ Detects R (evaluate X (S.proper w)) b v :=
  ⟨fun c => c.send (HEquiv.of_iso (compare r a)) (fun _ => rfl),
    fun c => c.send (HEquiv.of_iso (compare r a).symm) (fun _ => rfl)⟩

end
end WeakUnits.Theta.Indexed.Classified
