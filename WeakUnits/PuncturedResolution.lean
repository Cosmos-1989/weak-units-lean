module
public import WeakUnits.PuncturedFibres
public import WeakUnits.PartAsObject

@[expose] public section

/-! # The projection from strings to the resolution relative to the boundary -/
namespace WeakUnits.Theta.Presentation
open Site CutMaps CutMaps.Nerve Descent
open Pasting (Simp Arrow)
noncomputable section
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : Thin}
    (D : Presentation S A I) (H : Collapse C S) {m n k : Nat} {x y z : C.Obj}

def oldPoint (s : A.asPre.obj x) : (D.bundle x).obj n :=
  ⟨s.val,fun h => (h s.property).elim⟩

def base : Transform A.asPre.const D.relative where
  val _ := ⟨D.oldPoint,fun _ s => bundle_ext rfl (fun h => (h s.property).elim)⟩
  natural f s := bundle_ext rfl fun h => (h (A.stable f s.property)).elim

def framePoint (p : Frame D x n) : (D.bundle x).obj n :=
  ⟨p.label,fun _ => Join.factor p.path fun j =>
    D.onward (le_all p.path j) p.label ⟨p.leg,rfl⟩⟩

def resolve : Transform (D.fullBar H) D.relative where
  val _ := ⟨D.framePoint,fun u p => bundle_ext (p.label_change u) fun _ _ _ => rfl⟩
  natural f p := bundle_ext (p.label_pull f) fun _ _ _ => rfl

theorem overlap : (D.includeBar H).thenMap (D.resolve H) = (D.attachBar H).thenMap D.base :=
  Transform.ext fun _ _ p => bundle_ext rfl fun h => (h p.property).elim

theorem commute : (D.includeBar H).thenMap (D.evaluate H) =
    (D.attachBar H).thenMap A.embed.const := rfl

theorem old_iff (s : (D.bundle x).obj n) :
    (∃ t, D.oldPoint t = s) ↔ A.has s.1 := by
  constructor
  · rintro ⟨t,rfl⟩
    exact t.property
  intro h
  exact ⟨⟨_,h⟩,bundle_ext rfl fun k => (k h).elim⟩

theorem covered (s : (D.bundle x).obj n) (h : ¬ A.has s.1) :
    ∃ p, D.framePoint p = s := by
  let path := thenMap (s.2 h) (Join.incl _ _)
  have t : D.through s.1 (first path) := (first (s.2 h)).property
  obtain ⟨f,e⟩ := t
  exact ⟨⟨path,f⟩,bundle_ext e fun _ _ _ => rfl⟩

end
end WeakUnits.Theta.Presentation
