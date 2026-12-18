module
public import WeakUnits.QualifiedFibres
public import WeakUnits.EquivalenceOnFibres
public import WeakUnits.PathPrefixes

@[expose] public section

/-! # Fibre comparison for the relative mapping path factorization -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace MappingPath
open PathObject Track
variable {f : Map X Y} {g : Map A B} {r : Map C D}

open Arc (fibre)
variable (a : Map X A) (b : Map Y B)
    (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x))

theorem right_kan {p : Map X Z} {q : Map Y Z} (k : KanFibration p) :
    KanFibration (Fork.last p q) := by
  intro K U V i w t r e
  obtain ⟨u,l,d⟩ := k i w (t.post (Fork.first _ _)) (r.post q)
    (PartialMap.ext fun x v => (t.val x v).meet.trans (congrArg q.app (val_eq e x v)))
  exact ⟨Fork.make u r d,PartialMap.ext fun x v => Fork.Pair.ext
    (val_eq l x v) (val_eq e x v).symm,rfl⟩

theorem first_equiv {p : Map X Z} {q : Map Y Z} (y : Y.obj 0) :
    HEquiv (Over.map (Fork.last p q) p (f := Fork.first p q) (g := q)
      (fun t => t.meet) (x := y) (y := q.app y) rfl) := by
  apply HEquiv.of_trivial
  apply Over.trivial
  apply TrivialFibration.of_bijective
  · exact fun _ _ _ e => Fork.Pair.ext (congrArg Fork.Pair.fst e) (congrArg Fork.Pair.snd e)
  exact fun _ t => ⟨t,Fork.Pair.ext rfl rfl⟩

theorem first_test (k : KanFibration b) (x : A.obj 0)
    (e : HEquiv (Over.map a b h (x := x) (y := g.app x) rfl)) :
    HEquiv (Lifting.onFibre (finalMap a b h) (Fork.last b (last g)) ((sectionMap g).app x)) := by
  let c := induced a b h
  let z := (sectionMap g).app x
  let s := Over.map (f := sectionMap f) (g := sectionMap g) a c (natural a b h)
    (show (sectionMap g).app x = z from rfl)
  let p := Over.map (f := first f) (g := first g) c a (fun _ => rfl)
    (show (first g).app z = x from rfl)
  have i : HEquiv p := .of_trivial (Over.trivial _ _ _ _ (init_lift a b h k))
  have m : HEquiv s := .cancel_right i
    (show HEquiv (identity (fibre a x).toSimp) from ⟨identity _,.refl _,.refl _⟩)
  have key : (last g).app z = g.app x := B.ident _
  have j : HEquiv (Over.map (Fork.last b (last g)) b (f := Fork.first b (last g))
      (g := last g) (fun t => t.meet) key) := by
    generalize g.app x = y at key
    subst y
    exact first_equiv _
  apply HEquiv.cancel_right j
  apply HEquiv.cancel_left m
  refine (congrArg HEquiv (Eq.trans ?_ (rfl : Over.map a b h (x := x) (y := g.app x) rfl = _))).mpr e
  exact Map.ext fun t => Subtype.ext (Y.ident _)

end MappingPath
end WeakUnits.Pasting
