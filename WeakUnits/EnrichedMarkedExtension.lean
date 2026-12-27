module
public import WeakUnits.EnrichedContraction

@[expose] public section

/-! # Extending maps of the enriched nerve across parameterized weak arrows -/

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

def equivalences (M : Theta.Pre C → Prop) (x : (strings M).pt edge 0) :=
  MG.marked (C := atDegree M 0) x

theorem on_diagonal (g : Hom (family (strings M) K) Z) (e : MG.Accepts (equivalences M) g) :
    Lands (MG.arrows Z)
      (MG.extend hor (T := params M K) ((withParam (diagonal M) K).comp g)) := by
  intro p k x f i j
  let u := send (operator M (Delta.point j))
    (Rezk.pull (ordinalMap f) (ordinalMap (MG.stay i)) x.1)
  have v : equivalences M (MG.read u) :=
    (operator M (Delta.point j)).weak _ (x.1.property (f.mono 0 1 (by decide)) i)
  exact e (MG.read u) v (K.res () (Delta.point j) x.2)

theorem extend (d : CSS.Complete Z) (g : Hom (family (strings M) K) Z)
    (e : MG.Accepts (equivalences M) g) :
    ∃ a : Hom (family (marked M) K) Z,
      Homotopic ((withParam (includeStrings M) K).comp a) g := by
  let c := MG.comparison d.fibrant (MG.intervals d)
  obtain ⟨a,t⟩ := c.lift _ (on_diagonal g e)
  refine ⟨a,?_⟩
  erw [← compat c (K := K) a]
  exact t.pre (withParam (sectionMap M) K)

theorem detect (d : CSS.Complete Z) {a b : Hom (family (marked M) K) Z}
    (e : Homotopic ((withParam (includeStrings M) K).comp a)
      ((withParam (includeStrings M) K).comp b)) : Homotopic a b := by
  let c := MG.comparison d.fibrant (MG.intervals d)
  apply c.reflect (T := params M K)
  apply reflect (MG.intervals d)
  rw [compat,compat]
  exact e

/-- If every weak map of models is already invertible in a complete
target, restriction is a trivial fibration with no marking condition. -/
theorem raw (d : CSS.Complete Z)
    (k : ∀ (u : Hom (strings M) Z) x, equivalences M x → MG.Weak Z (u.app x)) :
    Trivial (restrict (includeStrings M) Z) := by
  have h : Invertible (restrict (includeStrings M) Z) := by
    apply of_test
    · intro K g
      have w : MG.Accepts (equivalences M) (unpack g) := by
        intro x t v
        let s : Hom (strings M) (family (strings M) K) :=
          ⟨fun {_ m} y => (y,K.res () (Delta.drop m) v),
            fun _ b y => Prod.ext rfl (K.comp () () b (Delta.drop _) v).symm⟩
        have a := k (s.comp (unpack g)) x t
        have q : K.res () (Delta.drop 0) v = v := by
          rw [← Delta.to_zero (Delta.ident 0)]
          exact K.ident v
        exact (congrArg (fun z => MG.Weak Z ((unpack g).app (p := edge) (k := 0) (x,z))) q).mp a
      obtain ⟨a,e⟩ := extend d (unpack g) w
      have u := e.enclosed
      erw [enclose_unpack] at u
      exact ⟨enclose a,u⟩
    intro K a b e
    have h := (detect d (K := K) (a := unpack a) (b := unpack b) e.unpacked).enclosed
    rw [enclose_unpack,enclose_unpack] at h
    exact h
  obtain ⟨s,l,r⟩ := h
  exact (MG.mono_pre (mono M) d.fibrant).zero.trivial s (fun t => l.pre t) r.symm

end
end WeakUnits.Rezk.Kan.Enriched
