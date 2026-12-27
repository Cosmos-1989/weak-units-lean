module
public import WeakUnits.SimplexComponents

@[expose] public section

/-! # Mapping spaces with a specified edge constrained to be degenerate -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}

abbrev stop : Delta 1 1 := stay 0

def flat (Z : Space.{1} 1) : Part (MapSpace (row 1) Z) where
  has x := (restrict (rowMap stop) Z).app x = x
  stable t s x h := ((restrict (rowMap stop) Z).nat t s x).trans (congrArg _ h)

def maps (a : Hom (row 1) A) (Z : Space.{1} 1) := pullback (restrict a Z) (flat Z)

def forget (a : Hom (row 1) A) (i : Hom A B) (Z : Space.{1} 1) :
    Hom (maps (a.comp i) Z).obj (maps a Z).obj :=
  land ((incl _).comp (restrict i Z)) (fun x => x.property)

theorem fibre (a : Hom (row 1) A) (m : Mono i) (d : Fibrant Z) :
    FibreMap (forget a i Z) := by
  intro t k u v e
  obtain ⟨w,l,r⟩ := (mono_power m d).zero t k (u.comp (incl _)) (v.comp (incl _))
    (congrArg (fun u => Hom.comp u (incl (maps a Z))) e)
  have h : Lands (maps (a.comp i) Z) w := fun x =>
    (congrArg (fun y => (maps a Z).has y) (app_eq r x)).mpr (v.app x).property
  exact ⟨land w h,Hom.ext fun x => Subtype.ext (app_eq l x),
    Hom.ext fun x => Subtype.ext (app_eq r x)⟩

theorem test (a : Hom (row 1) A) (i : Hom A B) (Z : Space.{1} 1) :
    Trivial (forget a i Z) ↔ ∀ {T : Space.{0} 0} (u : Hom T (MapSpace A Z)),
      Lands (maps a Z) u → Over (restrict i Z) u := by
  constructor
  · intro h T u e V v k
    have j : Lands (maps (a.comp i) Z) v :=
      fun x => (congrArg (fun y => (maps a Z).has y) (app_eq k x)).mpr (e x.val)
    obtain ⟨w,l,r⟩ := h ⟨T,V⟩ trivial (land v j) (land u e) (Hom.ext fun x => Subtype.ext (app_eq k x))
    exact ⟨w.comp (incl _),congrArg (fun s => Hom.comp s (incl _)) l,congrArg (fun s => Hom.comp s (incl _)) r⟩
  intro h t _ v u k
  obtain ⟨w,l,r⟩ := h (u.comp (incl _)) (fun x => (u.app x).property) t.face
    (v.comp (incl _)) (congrArg (fun s => Hom.comp s (incl _)) k)
  have j : Lands (maps (a.comp i) Z) w :=
    fun x => (congrArg (fun y => (maps a Z).has y) (app_eq r x)).mpr (u.app x).property
  exact ⟨land w j,Hom.ext fun x => Subtype.ext (app_eq l x),
    Hom.ext fun x => Subtype.ext (app_eq r x)⟩

end Pin

end MG

end
end WeakUnits.Rezk.Kan
