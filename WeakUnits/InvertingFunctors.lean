module
public import WeakUnits.FamilyAdjunction

@[expose] public section

/-! # The full union of components consisting of maps inverting designated arrows -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
variable {A X Y Z : Space.{1} 1} {K : Space.{1} 0} {M : X.pt edge 0 → Prop}

def selected (M : X.pt edge 0 → Prop) (Z : Space.{1} 1) : Part (MapSpace X Z) where
  has f := ∀ x, M x → ∀ i, Weak Z (f.app (x,(Delta.drop 1,()),Delta.point i))
  stable _ s _ e := fun x t i => e x t (s.app i)

theorem selected_closed (M : X.pt edge 0 → Prop) (Z : Space.{1} 1) : Closed (selected M Z) := by
  intro p k l s x h u m i
  let v : (prod X (simplex obj l)).pt edge l :=
    (X.res (Op.ident _) (Delta.drop l) u,(Delta.drop 1,()),Delta.ident _)
  have e (j : Fin (l+1)) : x.app (u,(Delta.drop 1,()),Delta.point j) =
      atVertex Z j (x.app v) := by
    refine Eq.trans ?_ (x.nat (Op.ident edge) (Delta.point j) v)
    have t : X.res (Op.ident edge) (Delta.point j)
        (X.res (Op.ident edge) (Delta.drop l) u) = u := by
      rw [X.comp,Op.id_comp,Delta.comp_drop,← Delta.to_zero (Delta.ident 0)]
      exact X.ident _
    exact congrArg x.app (Prod.ext t.symm rfl)
  exact (h u m 0).move ((congrArg (cls Z) (e (s.app 0))).trans
    ((same_class _ _ _).trans (congrArg (cls Z) (e i).symm)))

def Accepts (M : X.pt edge 0 → Prop) (f : Hom (family X K) Z) :=
  ∀ x, M x → ∀ t : K.pt () 0, Weak Z (f.app (x,t))

theorem lands_enclose {f : Hom (family X K) Z} (e : Accepts M f) :
    Lands (selected M Z) (enclose f) :=
  fun t x h i => e x h (K.res () (Delta.point i) t)

theorem accepts_unpack {g : Hom K (MapSpace X Z)} (e : Lands (selected M Z) g) :
    Accepts M (unpack g) := by
  intro x h t
  have v := e t x h 0
  have z : Delta.point (0 : Fin 1) = Delta.ident 0 := Delta.ext fun _ => by omega
  erw [z] at v
  exact v

def functors (M : X.pt edge 0 → Prop) (Z : Space.{1} 1) := (selected M Z).obj

theorem functors_fibrant (M : X.pt edge 0 → Prop) (k : Fibrant Z) :
    Fibrant (functors M Z) :=
  Closed.fibrant (selected_closed M Z) (k.mapSpace X)

variable {i : Hom X Y}

def markedPre (h : Lands (selected M Z) (restrict i Z)) :
    Hom (MapSpace Y Z) (functors M Z) :=
  land (restrict i Z) h

theorem into (i : Hom X Y) (M : X.pt edge 0 → Prop) (Z : Space.{1} 1)
    (h : ∀ x, M x → Weak Y (i.app x)) : Lands (selected M Z) (restrict i Z) := by
  intro p k t x e v
  let j : Hom Y (prod Y (simplex obj k)) :=
    ⟨fun y => (y,Op.drop _,(Delta.drop _).comp (Delta.point v)),fun _ _ _ => rfl⟩
  exact (h x e).map (j.comp t)

end MG

end
end WeakUnits.Rezk.Kan
