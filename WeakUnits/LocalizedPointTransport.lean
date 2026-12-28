module
public import WeakUnits.OriginalMappingEquivalence

@[expose] public section

/-! # Transporting strict agreement with ordinary arrows along a relative equivalence -/

namespace WeakUnits.Rezk.Kan.MG
open Ordinary (Relative RelFun)
open Tamsamani Transfer
open Classical
noncomputable section
variable {A : Relative.{1,0}} {I : Type} {U : I → A.Obj} {m k l : Nat}

variable {B : Relative.{1,0}} {F : RelFun A B} {x y : A.Obj}

theorem action_point (F : RelFun A B) (u : Ids A) (v : Ids B) (f : A.Hom x y) (k : Nat) :
    (action F u v x y).app ((localizedPoints u x y).app (p := ()) (k := k) f) =
      (localizedPoints v (F.obj x) (F.obj y)).app (p := ()) (k := k) (F.map f) :=
  Subtype.ext (congrArg ((localize v).app (p := edge) (k := k)) (segment_natural F f k))

variable {K : Space.{0} 0}

/-- A mapping-space comparison from a small complex descends along
a relative equivalence, retaining each prescribed ordinary arrow. -/
theorem lift_comparison (u : Ids A) (v : Ids B) (e : Equivalence F)
    (j : Hom (Tamsamani.Zero.pointwise (A.Hom x y)) K) (d : Mono j)
    (a : Hom K (maps v (F.obj x) (F.obj y))) (t : Invertible a)
    (p : ∀ {k} (f : A.Hom x y), a.app (j.app (p := ()) (k := k) f) =
      (localizedPoints v (F.obj x) (F.obj y)).app (p := ()) (k := k) (F.map f)) :
    ∃ b : Hom K (maps u x y), Invertible b ∧ j.comp b = localizedPoints u x y ∧
      Homotopic (b.comp (action F u v x y)) a := by
  have l := mapping_equivalence u v e x y
  have w : j.comp a = (localizedPoints u x y).comp (action F u v x y) :=
    Hom.ext fun f => (p f).trans (action_point F u v f _).symm
  obtain ⟨b,r,h⟩ := lift_under_mono d a _ _ (maps_kan u x y) l w
  exact ⟨b,l.cancel_right (t.replace h.symm),r,h⟩

end
end WeakUnits.Rezk.Kan.MG
