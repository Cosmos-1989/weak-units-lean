module
public import WeakUnits.IntervalImages
public import WeakUnits.SegalRelations

@[expose] public section

/-! # Reading and assembling a strict presheaf on the inert globes -/
namespace WeakUnits.Theta
open Site
namespace Expansion
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K : SetPre C}

structure Core (S : Support C) (x : C.Obj) (K : SetPre C) where
  val : ∀ {g} (i : C.hom g x), S.globe g → S.inert i → K.obj g
  res : ∀ {g t} (i : C.hom g x) (j : C.hom t x) h k u v (p : C.hom g t),
    C.mul p j = i → val i h u = K.res p (val j k v)

namespace Core
variable (a : Core S x K)

noncomputable def label : Label (S.core x) K where
  val f h := K.res (S.principal f) (a.val (S.embed f) h (S.spec f).2.1)
  natural := by
    intro y z f g h
    obtain ⟨d,w,e⟩ := S.pre f g
    have c := a.res _ _ (S.subglobe w h) h (S.spec (C.mul f g)).2.1 (S.spec g).2.1 d e
    exact (congrArg (K.res (S.principal (C.mul f g))) c).trans
      ((K.comp _ _ _).trans ((congrArg (fun u => K.res u _) (S.principal_pre f g e)).trans
        (K.comp _ _ _).symm))

theorem read (i : C.hom g x) (h : S.globe g) (p : S.inert i) :
    a.label.val i (S.coreAt p h) = a.val i h p :=
  (a.res _ _ h (S.coreAt p h) p (S.spec i).2.1 _ (S.spec i).2.2).symm

theorem build (k : StrictSegal S K) : ∃ r : K.obj x, ∀ {g} (i : C.hom g x) h p,
    K.res i r = a.val i h p := by
  obtain ⟨q,v⟩ := (k x).onto a.label
  exact ⟨q.point,fun i h p => (q.repr i).trans
    ((Label.at_eq v i (S.coreAt p h)).trans (a.read i h p))⟩

theorem eq (k : StrictSegal S K) {r s : K.obj x}
    (h : ∀ {g} (i : C.hom g x), S.globe g → S.inert i → K.res i r = K.res i s) : r = s := by
  apply (k x).separated
  intro g i a
  obtain ⟨t,p,q,b,e,rfl⟩ := (S.core_iff i).mp a
  rw [← K.comp,← K.comp,h q b e]

theorem constant (k : Strings.ConstantOn S) {D : Type} (p : Core S x (discrete C D)) :
    ∃ d : D, ∀ {g} (i : C.hom g x) h u, p.val i h u = d := by
  obtain ⟨q,v⟩ := (k x D).onto p.label
  exact ⟨q.point,fun i h u => (p.read i h u).symm.trans
    ((Label.at_eq v i (S.coreAt u h)).symm.trans (q.repr i).symm)⟩

end Core
end Expansion
end WeakUnits.Theta
