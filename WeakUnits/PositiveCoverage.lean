module
public import WeakUnits.PositiveComponentTests

@[expose] public section

/-! # The recursive component test on arbitrary fibrant positive targets -/
namespace WeakUnits.Cells.Native.Recognition.PositiveFamily
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open GlobeTest (Obj space Good transfer)
open Disks (globes)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

variable {E F : B → Space (site n)} {U : Tower w S n}

abbrev LabelsAt (U : Tower w S n) (E : B → Space (site n)) :=
  ∀ a, Mor (U.nerve a) (E a)

def Test : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    (U : Tower w S n) → {E : B → Space (site n)} → LabelsAt U E → Prop
  | _,_,_,_,.last _,_,q => Hits q ∧ Separates q
  | _,_,_,_,.step _ _ U,_,q => Hits q ∧ Test U (onHom q)

theorem invariant (q : LabelsAt U E) (p : LabelsAt U F)
    (g : ∀ a, Mor (E a) (F a)) (e : ∀ a, (q a).seq (g a) = p a)
    (k : ∀ a, Good (E a)) (l : ∀ a, Good (F a)) (u : ∀ a, (g a).Weak) :
    Test U q ↔ Test U p := by
  induction U with
  | last L =>
    exact and_congr (hit_iff q p g e u) (separates_iff q p g e u)
  | step h A U ih =>
    exact and_congr (hit_iff q p g e u)
      (ih (onHom q) (onHom p) (change q p g e) (changed q p g e)
        (good q k) (good p l) (equivalent q p g e k l u))

theorem hits_dense {N : System A.next (site n)}
    {Y : B → Pre (theta (n+1))}
    (q : ∀ a, Mor ((extend h N).space a) (restrict (site (n+1)) (Y a))) :
    Hits (n := n+1) q ↔ Labels.Joint.Dense q := by
  constructor
  · intro r a v
    obtain ⟨t,e⟩ := r a v
    let u : String N a (pt (theta n)) := t
    exact ⟨u.node 0 (Nat.zero_le _),
      (congrArg (fun s => ((Y a).obj (theta (n+1)).pt).cls (label (n := n+1) q a s))
        (String.point_empty u)).trans e⟩
  intro r a v
  obtain ⟨x,e⟩ := r a v
  exact ⟨String.point N x,e⟩

theorem restriction {Y : B → Pre (theta n)} (q : Family U Y) :
    Test U q ↔ Covers U q := by
  induction U with
  | last L => exact exact_iff q
  | step h A U ih =>
    exact and_congr (hits_dense q)
      (ih (Labels.Joint.individual q))

end
end WeakUnits.Cells.Native.Recognition.PositiveFamily
