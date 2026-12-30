module
public import WeakUnits.NonunitalTower
public import WeakUnits.IsomorphicSubdomains

@[expose] public section

/-! # Proper factors and their families under a change of nonunital model -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Positive Positive.PureSite
open Positive.PureSite.Term (Cell Direct Closed sections)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q A B : Four.{0}}
    {I O : Type} {U V : SetPre (siteCat n)}

def Identification.nerve (e : Identification P Q) (v : View n) :
    SetIso (v.nerve P) (v.nerve Q) where
  to := v.map e.hom
  inv := v.map e.inv
  left s := by rw [← v.mul, e.forward, v.one]
  right s := by rw [← v.mul, e.backward, v.one]

theorem factor_map (f : NatMap U V) {p q : Cell U} (h : Direct U p q) :
    Direct V (f.app p) (f.app q) := by
  cases h with
  | part k d s a w =>
    unfold PureSite.Term.total
    rw [f.natural, f.natural, f.natural]
    exact .part k d (f.app s) a w

theorem closed_pull (f : NatMap U V) {D : Cell V → Prop} (h : Closed D) :
    Closed (fun q : Cell U => D (f.app q)) :=
  fun _ _ r => h (factor_map f r)

theorem sections_image (e : SetIso U V) {D : Cell V → Prop} (h : Closed D) :
    Extension.image e (sections (closed_pull e.to h)) = sections h := by
  apply Part.ext
  intro x s
  have g (k : ¬ low n x) :
      e.to.app (PureSite.Term.total k (e.inv.app s)) = PureSite.Term.total k s := by
    unfold PureSite.Term.total
    rw [e.to.natural,e.right]
  exact ⟨fun t => ⟨t.1,fun k => (congrArg D (g k)).mp (t.2 k)⟩,
    fun t => ⟨t.1,fun k => (congrArg D (g k)).mpr (t.2 k)⟩⟩

end
end WeakUnits.Theta.Indexed.Computads
