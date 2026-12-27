module
public import WeakUnits.LocalizationMapping

@[expose] public section

/-! # Representability of horizontal evaluation, with space-valued parameters -/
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

abbrev key (m : Nat) : Shape 1 := (m,())
abbrev op (d : Delta k m) : Op (key k) (key m) := (d,())

theorem mono_power {A : Space.{u} 1} {B : Space.{v} 1} {i : Hom A B}
    (m : Mono i) (d : Fibrant Z) : FibreMap (pre i Z) := by
  rintro _ ⟨T,U,j,rfl⟩
  apply transpose_lift
  apply m.ortho_iff.mpr
  exact transpose_lift ((d.pre_large (range i)).lift U j)

def evaluateRow (Z : Space.{1} 1) (m) : Hom (MapSpace (row m) Z) (layer Z m) where
  app {_ k} f := f.app (Delta.ident m,(Delta.drop m,()),Delta.ident k)
  nat _ s f := f.nat (Op.ident (key m)) s (Delta.ident m,(Delta.drop m,()),Delta.ident _)

def element (Z : Space.{1} 1) (m) : Hom (layer Z m) (MapSpace (row m) Z) where
  app x := {
    app y := Z.res (op y.1) y.2.2 x
    nat a s y := (Z.comp a (op y.1) s y.2.2 x).symm }
  nat _ s x := Hom.ext fun y => Z.comp (op y.1) (Op.ident (key m)) y.2.2 s x

theorem row_id (Z : Space.{1} 1) (m) :
    (element Z m).comp (evaluateRow Z m) = Hom.id _ := Hom.ext fun _ => Z.ident _

theorem elem_id (Z : Space.{1} 1) (m) :
    (evaluateRow Z m).comp (element Z m) = Hom.id _ := by
  apply Hom.ext
  intro p k f
  apply Hom.ext
  intro q l x
  have e := (f.nat (show Op q (key m) from (x.1,())) x.2.2
    (Delta.ident m,(Delta.drop m,()),Delta.ident k)).symm
  exact e.trans (congrArg f.app (Prod.ext rfl
    (Prod.ext (Op.to_zero x.2.1).symm rfl)))

theorem act_element (Z : Space.{1} 1) (v : Delta n m) :
    (act Z v).comp (element Z n) = (element Z m).comp (restrict (rowMap v) Z) :=
  Hom.ext fun x => Hom.ext fun y =>
    Z.comp (op y.1) (op v) y.2.2 (Delta.ident _) x

theorem eval_act (Z : Space.{1} 1) (v : Delta n m) :
    (restrict (rowMap v) Z).comp (evaluateRow Z n) = (evaluateRow Z m).comp (act Z v) :=
  Hom.ext fun x =>
    x.nat (show Op (key n) (key m) from (v,())) (Delta.ident _)
      (Delta.ident m,(Delta.drop m,()),Delta.ident _)

theorem row_mono {v : Delta n m} (h : Function.Injective v.app) :
    Mono (rowMap v) :=
  fun _ _ _ _ e => Delta.ext fun i => h (congrArg (fun t => Delta.app t i) e)

theorem act_fibration (k : Fibrant Z) {v : Delta n m} (h : Function.Injective v.app) :
    FibreMap (act Z v) := by
  have d := (mono_power (row_mono h) k).zero
  intro t c a b e
  have j : (a.comp (element Z m)).comp (restrict (rowMap v) Z) =
      (incl _).comp (b.comp (element Z n)) :=
    (congrArg (Hom.comp a) (act_element Z v).symm).trans
      (congrArg (fun u => Hom.comp u (element Z n)) e)
  obtain ⟨w,l,r⟩ := d t c _ _ j
  exact ⟨w.comp (evaluateRow Z m),(congrArg (fun u => Hom.comp u (evaluateRow Z m)) l).trans
    (congrArg (Hom.comp a) (row_id _ _)),(congrArg (Hom.comp w) (eval_act Z v).symm).trans
      ((congrArg (fun u => Hom.comp u (evaluateRow Z n)) r).trans
        (congrArg (Hom.comp b) (row_id _ _)))⟩

end MG

end
end WeakUnits.Rezk.Kan
