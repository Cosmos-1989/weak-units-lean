module
public import WeakUnits.DiagramEdges

@[expose] public section

/-! # Horizontal pasting of two based diagrams at the common vertex -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} (C : Computad Z)
open Theta.Strings Theta.Collapse.Wreath

noncomputable abbrev inner₁ := (topGlobe 1).obj
noncomputable abbrev up₁ := susp (C := theta 2) (theta 2).pt

theorem leg_low (s : Side) :
    (Reduction.top 2).r.map ((Reduction.top 3).r.map (leg (C := theta 3) up₁ s)) =
      leg (C := theta 1) inner₁ s := by
  cases s <;> refine Hom.ext rfl (fun i j h k => ?_)
  · obtain rfl := edge_unique (0 : Fin 2) k
    exact Hom.ext rfl (fun _ _ _ _ => rfl)
  · obtain rfl := edge_unique (1 : Fin 2) k
    exact Hom.ext rfl (fun _ _ _ _ => rfl)
  exact Hom.ext rfl (fun _ _ _ _ => rfl)

theorem lift_triangle {p q r : C.Globe₂}
    (h : Triangle (C := theta 1) C.nerve₂ inner₁ p q r) :
    Triangle (C := theta 3) C.two up₁ p q r := by
  obtain ⟨t,u,v,w⟩ := h
  refine ⟨t,?_,?_,?_⟩
  · exact (congrArg (fun f => C.nerve₂.res f t) (leg_low .fst)).trans u
  · exact (congrArg (fun f => C.nerve₂.res f t) (leg_low .snd)).trans v
  exact (congrArg (fun f => C.nerve₂.res f t) (leg_low .out)).trans w

noncomputable abbrev horizontalArrow (p : C.Globe₂) :=
  arrowAt C.low.plane.typed (x := inner₁) (C.low.plane.write p)

theorem horizontal_total (p : C.Globe₂) :
    (C.horizontalArrow p).val.1.total = p.principal.val :=
  (p.panel.base_edge (0 : Fin 1)).symm

noncomputable def across (p q : C.Globe₂) : C.Globe₂ :=
  C.low.plane.read (arrowPanel C.low.plane.typed (x := inner₁)
    (C.low.plane.typed.mul (C.horizontalArrow p) (C.horizontalArrow q)))

theorem horizontal_match {p q : C.Globe₂} (h : p.dst = q.src) :
    C.low.plane.typed.dst (C.horizontalArrow p) = C.low.plane.typed.src (C.horizontalArrow q) :=
  Prod.ext rfl h

theorem across_triangle {p q : C.Globe₂} (h : p.dst = q.src) :
    Triangle (C := theta 3) C.two up₁ p q (C.across p q) := by
  let L := C.low.plane
  have u (r : C.Globe₂) : L.readMap.app (x := susp (C := theta 1) inner₁)
      (arrowPanel L.typed (C.horizontalArrow r)) = r :=
    (congrArg L.read (arrow_one L.typed rfl : arrowPanel L.typed (C.horizontalArrow r) =
      L.write r)).trans (L.read_write r)
  have k := (pair_value (C.horizontal_match h)).map L.readMap
  apply C.lift_triangle
  erw [u p,u q] at k
  exact k

theorem across_value {p q : C.Globe₂} (h : p.dst = q.src) :
    (C.across p q).principal.val = p.principal.val.tensor q.principal.val := by
  have e := val_cat (C.horizontal_match h)
  have first : (C.horizontalArrow (C.across p q)).val.1 =
      (free P).stack.mul (C.horizontalArrow p).val.1 (C.horizontalArrow q).val.1 :=
    congrArg Prod.fst e
  rw [← C.horizontal_total (C.across p q),first]
  exact ((free P).stack.total (p := (C.horizontalArrow p).val.1)
    (q := (C.horizontalArrow q).val.1) rfl).trans
    (both Cell.tensor (C.horizontal_total p) (C.horizontal_total q))

theorem across_start {p q : C.Globe₂} (h : p.dst = q.src) : (C.across p q).src = p.src :=
  congrArg (fun x => x.2.1) (val_cat (C.horizontal_match h))

theorem across_stop {p q : C.Globe₂} (h : p.dst = q.src) : (C.across p q).dst = q.dst :=
  congrArg (fun x => x.2.2) (val_cat (C.horizontal_match h))

end WeakUnits.Rewriting.Computad
