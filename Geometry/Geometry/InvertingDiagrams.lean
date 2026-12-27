module
public import Geometry.DiscreteNerve
public import WeakUnits.RezkLocalization

@[expose] public section

/-! # Maps of the ordinary nerve which invert all weak arrows -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Chain)
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {H Z : Diagram.{1}} {m n k : ℕ}

open Rezk.Kan hiding pre post
variable {K L : SSet.{1}}

def plainMaps (C : Relative.{1,0}) (H : Diagram.{1}) :
    Large.nerve (MapSpace (MG.ordinary C) (read H)) ≅ Mapping (ordinary C) H :=
  (raiseMaps _ _).trans {
    hom := pre (plain C).inv H
    inv := pre (plain C).hom H
    hom_inv_id := by rw [← pre_comp,Iso.hom_inv_id,pre_id]
    inv_hom_id := by rw [← pre_comp,Iso.inv_hom_id,pre_id] }

abbrev Inverting (C : Relative.{1,0}) (H : Diagram.{1}) :=
  Large.nerve (MG.inverting C (read H))

def inclusion (C : Relative.{1,0}) (H : Diagram.{1}) :
    Inverting C H ⟶ Large.nerve (MapSpace (MG.ordinary C) (read H)) :=
  Large.induced (incl (MG.selected (MG.marks C) (read H)))

def forgetMarks (C : Relative.{1,0}) (H : Diagram.{1}) :
    Inverting C H ⟶ Mapping (ordinary C) H :=
  inclusion C H ≫ (plainMaps C H).hom

instance (C : Relative.{1,0}) (H : Diagram.{1}) : Mono (forgetMarks C H) := by
  have : Mono (inclusion C H) :=
    (NatTrans.mono_iff_mono_app _).mpr fun a => (mono_iff_injective _).mpr
      (fun _ _ h => Subtype.ext h)
  unfold forgetMarks
  infer_instance

theorem inverting_kan (C : Relative.{1,0}) (d : Complete H) : SSet.KanComplex (Inverting C H) :=
  Large.kan (MG.functors_fibrant _ d.fibrant)

/-- Test the underlying arrow of a one-simplex, and every parameter vertex. -/
def Accepts (a : tensor (ordinary C) K ⟶ H) : Prop :=
  ∀ x : ComposableArrows (Base C) 1,
    weak C (x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) →
    ∀ t : K _⦋0⦌, MG.Weak (read H) ((a.app (op ⦋1⦌)).app (op ⦋0⦌) (x,t))

def raw (a : K ⟶ Mapping (ordinary C) H) :
    Tamsamani.Hom (Large.large K) (MapSpace (MG.ordinary C) (read H)) :=
  Large.back (a ≫ (plainMaps C H).inv)

theorem accepts_iff (a : K ⟶ Mapping (ordinary C) H) :
    Accepts (represent _ _ K a) ↔ Lands (MG.selected (MG.marks C) (read H)) (raw a) := by
  constructor
  · intro h
    have e : MG.Accepts (MG.marks C) (unpack (raw a)) := fun x w t => h (chain x) w t
    have v : Lands (MG.selected (MG.marks C) (read H)) (enclose (unpack (raw a))) :=
      MG.lands_enclose e
    rw [enclose_unpack] at v
    exact @v
  intro h x w t
  have d := MG.accepts_unpack h (string x) w t
  change MG.Weak (read H) (((represent (ordinary C) H K a).app (op ⦋1⦌)).app (op ⦋0⦌)
    (chain (string x),t)) at d
  have e : chain (string x) = x := (chains C 1).apply_symm_apply x
  rw [e] at d
  exact d

end
end WeakUnits.Geometry.Localization
