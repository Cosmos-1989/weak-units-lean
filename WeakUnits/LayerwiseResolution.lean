module
public import WeakUnits.HorizontalCoinduction
public import WeakUnits.SingleHomotopy

@[expose] public section

/-! # Comparing fibrant replacements of diagrams with levelwise homotopy inverses -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v
variable {m n k l r : Nat}

theorem resolution_square {S T A B : Space.{1} n} {i : Hom S A} {j : Hom T B}
    {p : Hom S T} {q : Hom A B} (a : Anodyne i) (b : Anodyne j)
    (x : Fibrant A) (y : Fibrant B) (e : i.comp q = p.comp j) (h : Invertible p) :
    Invertible q := by
  obtain ⟨r,l,t⟩ := h
  obtain ⟨s,u⟩ := b.extend x (r.comp i)
  refine ⟨s,a.reflect x ?_,b.reflect y ?_⟩
  · change Homotopic i ((i.comp q).comp s)
    rw [e]
    change Homotopic i (p.comp (j.comp s))
    rw [u]
    exact l.post i
  change Homotopic j ((j.comp s).comp q)
  rw [u]
  change Homotopic j (r.comp (i.comp q))
  rw [e]
  exact t.post j

/-- No fibrancy or naturality is required of the chosen degreewise inverses. -/
theorem layerwise_resolution {X Y : Space.{1} (n+1)} {f : Hom X Y}
    (h : ∀ m, Invertible (Rows.level f m)) : Trivial (compare f) := by
  apply Rows.invertible_of_fibre (isFibreMap f)
  intro m
  exact resolution_square (Rows.anodyne (enter_anodyne f) m)
    (Rows.anodyne (eta_anodyne Y) m) (Rows.fibrant (total_fibrant f) m)
    (Rows.fibrant (isFibrant Y) m) rfl (h m)

theorem layerwise_restrict {X Y Z : Space.{1} (n+1)} {f : Hom X Y}
    (h : ∀ m, Invertible (Rows.level f m)) (d : Fibrant Z) :
    Invertible (restrict f Z) :=
  invertible_restrict (layerwise_resolution h) d

theorem layerwise_extend {X Z : Space.{1} (n+1)} (U : Part X)
    (h : ∀ m, Invertible (Rows.level (incl U) m)) (d : Fibrant Z) : Extends U Z := by
  obtain ⟨s,l,r⟩ := layerwise_restrict h d
  have t := (d.restriction U).trivial s (fun a => l.pre a) r.symm
  obtain ⟨u,e⟩ := section_of_lifts t.lifts
  intro f
  exact ⟨value ((name f).comp u),congrArg value
    (show ((name f).comp u).comp (restrict (incl U) Z) = name f from
      Hom.ext fun x => e ((name f).app x))⟩

end
end WeakUnits.Rezk.Kan
