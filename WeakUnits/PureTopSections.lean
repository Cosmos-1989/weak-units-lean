module
public import WeakUnits.PurePrincipal

@[expose] public section

/-! # Sections of the pure core outside the lower skeleton -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}

variable {a b c : (siteCat n).Obj} {Y : Pre (siteCat n)}
open Pasting.Arc (atEnd)

theorem core_high (r : c ≠ (siteCat n).pt) (f : (siteCat n).hom a c)
    (k : ((system n).core c).has f) (h : ¬ low n a) :
    a = peak n ∧ (system n).inert f := by
  obtain ⟨b,p,q,g,i,rfl⟩ := ((system n).core_iff f).mp k
  have s : b ≠ (siteCat n).pt := by
    rintro rfl
    cases c with
    | none => exact r rfl
    | some => cases q
  obtain rfl := high_globe g (positive_high p h s)
  exact ⟨(only_top p h).1,(system n).inert_mul (globe_pre p) i⟩

theorem inputs (r : c ≠ (siteCat n).pt) (f : (siteCat n).hom a c) (h : ¬ low n a) :
    (union c).has f ↔ a = peak n ∧ (system n).inert f := by
  rw [membership f r]
  constructor
  · intro k
    exact core_high r f (k.resolve_right h) h
  rintro ⟨rfl,i⟩
  exact .inl ((system n).coreAt i (peak_globe n))

abbrev Port (c : (siteCat n).Obj) :=
  {i : (siteCat n).hom (peak n) c // (system n).inert i}

def lower (s : Label ((bound n).sk c) (Y.level 1)) (f : (siteCat n).hom a c) (h : low n a) :
    (Y.obj a).obj 1 := s.val f ((bound n).source f h)

def Aligned (s : Label ((bound n).sk c) (Y.level 1)) (i : (siteCat n).hom (peak n) c)
    (p : (Y.obj (peak n)).obj 1) :=
  ∀ {a} (f : (siteCat n).hom a (peak n)) (k : low n a),
    (Y.act f).app p = lower s ((siteCat n).mul f i) k

def Runs (e : Fin 2 → (Y.obj c).obj 0) (i : (siteCat n).hom a c) (p : (Y.obj a).obj 1) :=
  ∀ j, atEnd p j = (Y.act i).app (e j)

structure InputPaths (e : Fin 2 → (Y.obj c).obj 0)
    (s : Label ((bound n).sk c) (Y.level 1)) where
  edge : Port c → (Y.obj (peak n)).obj 1
  ends : ∀ i, Runs e i.val (edge i)
  sides : ∀ i, Aligned s i.val (edge i)
  rim : ∀ {a} (f : (siteCat n).hom a c) (k : low n a), Runs e f (lower s f k)


end
end WeakUnits.Theta.Positive.PureSite
