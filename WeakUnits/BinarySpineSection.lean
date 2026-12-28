module
public import WeakUnits.BinarySpineProjection
public import WeakUnits.MonicExtensions

@[expose] public section

/-! # Simplicial composition obtained from the actual binary Segal fibration -/

namespace WeakUnits.Rezk.Kan.MG.Triangle
open Tamsamani Transfer
noncomputable section
universe u v w z
variable {X Y : Space.{1} 1} {x y t : Object X} {x' y' t' : Object Y}
  {K : Space.{u} 0} {L : Space.{v} 0}

theorem pack_mono (x y t : Object X) : Mono (pack x y t) := by
  intro p k a b h
  have l := congrArg Subtype.val (congrFun h 0)
  have r := congrArg Subtype.val (congrFun h 1)
  exact Prod.ext (Subtype.ext l) (Subtype.ext r)

theorem pack_spine (x y t : Object X) : (spine x y t).comp (pack x y t) = segalMap (triple x y t) := by
  apply Hom.ext
  intro p k a
  funext i
  rcases two i with rfl|rfl <;> rfl

theorem trivial (d : CSS.Complete X) (x y t : Object X) : Trivial (spine x y t) := by
  intro v _ a b h
  have u := FixedSpine.trivial d (triple x y t)
  rw [← pack_spine] at u
  obtain ⟨g,s,r⟩ := u v True.intro a (b.comp (pack x y t))
    (congrArg (fun w => Hom.comp w (pack x y t)) h)
  exact ⟨g,s,Hom.ext fun {_ k} z => pack_mono x y t () k (app_eq r z)⟩

def fill (d : CSS.Complete X) (x y t : Object X) : Hom (sides x y t) (diagram x y t) :=
  (section_of_lifts (trivial d x y t).lifts).choose

theorem face (d : CSS.Complete X) (x y t : Object X) :
    (fill d x y t).comp (spine x y t) = Hom.id _ :=
  Hom.ext (section_of_lifts (trivial d x y t).lifts).choose_spec

def compose (d : CSS.Complete X) (x y t : Object X) : Hom (sides x y t) (fixedHom X x t) :=
  (fill d x y t).comp (long x y t)

theorem any_filler (d : CSS.Complete X) (r : Hom K (diagram x y t)) :
    Homotopic (r.comp (long x y t)) ((r.comp (spine x y t)).comp (compose d x y t)) := by
  have c : Homotopic r ((r.comp (spine x y t)).comp (fill d x y t)) := by
    apply (trivial d x y t).invertible.reflect
    have e := congrArg (Hom.comp (r.comp (spine x y t))) (face d x y t)
    change Homotopic _ ((r.comp (spine x y t)).comp ((fill d x y t).comp (spine x y t)))
    rw [e]
    exact .refl _
  exact c.post (long x y t)

end
end WeakUnits.Rezk.Kan.MG.Triangle
