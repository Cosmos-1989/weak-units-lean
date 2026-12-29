module
public import Geometry.EnrichedNerveEquivalence
public import WeakUnits.AdjoiningTransport
public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer

@[expose] public section

/-! # The strict adjoining diagram with one relation per face -/
namespace WeakUnits.Geometry.Unital
open CategoryTheory Limits Categories Opposite
open Theta Theta.Site StrictTower Sites.CollapseQuotient
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ}

namespace Adjoining
variable {X Y T : V.Obj} {z w : (theta n).Obj} {I : Type}
variable (P : Tests V n) (d : GlobeFaces (Support.thetaSystem n) z w)
    (a : I → Bool → V.Hom (P.shape z) X)

/-- One object for the old skeleton and one per generating globe.
The two arrows for each face are the face inclusion and its prescribed value. -/
abbrev span (I : Type) : MultispanShape.{0,0} :=
  ⟨I × Bool,Option I,fun e => some e.1,fun _ => none⟩

def diagram : MultispanIndex (span I) (Base V) where
  left _ := ⟨P.shape z⟩
  right j := match j with
    | none => ⟨X⟩
    | some _ => ⟨P.shape w⟩
  fst e := P.on (d.face e.2)
  snd e := a e.1 e.2

def leg (l : V.Hom X Y) (t : I → V.Hom (P.shape w) Y) :
    ∀ j, (diagram P d a).right j ⟶ (⟨Y⟩ : Base V)
  | none => l
  | some i => t i

variable {P d a} {l : V.Hom X Y} {t : I → V.Hom (P.shape w) Y}

def cone (e : ∀ i b, V.mul (P.on (d.face b)) (t i) = V.mul (a i b) l) :
    Multicofork (diagram P d a) :=
  Multicofork.ofπ _ ⟨Y⟩ (leg P d a l t) (fun j => e j.1 j.2)

theorem factor (v : P.Adjoins d l t a) (E : Multicofork (diagram P d a)) :
    ∃ q : (cone v.sides).pt ⟶ E.pt, (∀ j, (cone v.sides).π j ≫ q = E.π j) ∧
      ∀ r : (cone v.sides).pt ⟶ E.pt, (∀ j, (cone v.sides).π j ≫ r = E.π j) → r = q := by
  obtain ⟨q,u,k,m⟩ := v.universal (T := E.pt.val) (E.π none)
    (fun i => E.π (some i)) (fun i b => E.condition (i,b))
  refine ⟨q,?_,fun r e => m r (e none) fun i => e (some i)⟩
  rintro (_ | i)
  · exact u
  · exact k i

def colimit (v : P.Adjoins d l t a) : IsColimit (cone v.sides) :=
  Multicofork.IsColimit.mk _ (fun E => (factor v E).choose)
    (fun E => (factor v E).choose_spec.1) (fun E => (factor v E).choose_spec.2)

theorem adjoins (e : ∀ i b, V.mul (P.on (d.face b)) (t i) = V.mul (a i b) l)
    (k : IsColimit (cone e)) : P.Adjoins d l t a := by
  refine ⟨e,?_⟩
  intro T p b h
  let E := cone (d := d) (P := P) (l := p) (t := b) (a := a) h
  have r (i : Option I) : (cone e).π i ≫ k.desc E = E.π i :=
    k.fac E (WalkingMultispan.right i)
  refine ⟨k.desc E,r none,fun i => r (some i),?_⟩
  intro q u s
  apply Multicofork.IsColimit.hom_ext (T := E.pt) k
  rintro (_ | i)
  · exact u.trans (r none).symm
  · exact (s i).trans (r (some i)).symm

theorem criterion (h : P.ForFaces z w) :
    GlobularTest.Free d (P.map l) t a ↔ ∃ e, Nonempty (IsColimit
      (cone (d := d) (P := P) (l := l) (t := t) (a := a) e)) := by
  rw [← Tests.adjoins_iff h]
  exact ⟨fun v => ⟨v.sides,⟨colimit v⟩⟩,fun ⟨e,⟨k⟩⟩ => adjoins e k⟩

end Adjoining
end
end WeakUnits.Geometry.Unital
