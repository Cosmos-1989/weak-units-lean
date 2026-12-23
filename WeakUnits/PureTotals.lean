module
public import WeakUnits.PurePrincipal
public import WeakUnits.NativeBeadReading
public import WeakUnits.NativeBinary

@[expose] public section

/-! # Total composite of a labelled pure pasting diagram -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

/-- A pure shape of maximal height. -/
structure Profile (n : Nat) where
  shape : (theta n).Obj
  pure : Pure n shape
  tall : Tall n shape

namespace Profile

def disk (n) : Profile n := ⟨_,pure_globe _ _ (topGlobe n).globe,top_tall _⟩

def large (P : Profile n) := ¬ (Support.thetaSystem n).globe P.shape

def copies (P : Profile n) (l : Nat) (h : 0 < l) : Profile (n+1) :=
  ⟨rep P.shape l,pure_block P.pure l,⟨⟨0,h⟩,P.tall⟩⟩

abbrev one (P : Profile n) := P.copies 1 Nat.zero_lt_one
abbrev two (P : Profile n) := P.copies 2 (by decide)
abbrev three (P : Profile n) := P.copies 3 (by decide)

theorem single {P : Profile n} (p : P.large) : P.one.large :=
  fun g => p (g.2 (0 : Fin 1))

theorem pair (P : Profile n) : P.two.large :=
  fun g => Nat.not_succ_le_self 1 g.1

theorem triple (P : Profile n) : P.three.large :=
  fun g => Nat.not_succ_le_self 1 (Nat.le_trans (by decide : 2 ≤ 3) g.1)

abbrev arrow (P : Profile n) := (topGlobe n).arrow P.shape

theorem pos (P : Profile n) : (site n).has P.arrow :=
  PureSite.principal_mem _ P.pure P.tall

theorem active (P : Profile n) : (Support.thetaSystem n).active P.arrow :=
  (topGlobe n).active _

end Profile

abbrev headLayer (N : System S (site n)) := N.atShape (topGlobe n).obj

def total (N : System S (site n)) (P : Profile n) {a : B}
    (x : (N.atShape P.shape).X a) : (headLayer N).X a :=
  (N.pull _ P.pos).val _ x

variable {P Q : Profile n} {N : System S (site n)}

theorem total_active (f : (theta n).hom P.shape Q.shape) (p : (site n).has f)
    (k : (Support.thetaSystem n).active f) (x : (N.atShape Q.shape).X a) :
    total N P ((N.pull f p).val _ x) = total N Q x := by
  refine (N.comp _ _ P.pos p x).trans ?_
  have e := thetaGlobeActiveEq n (topGlobe n).globe
    ((Support.thetaSystem n).active_mul P.active k) Q.active
  simp only [total, e]

theorem total_of_active (f : (theta n).hom (topGlobe n).obj Q.shape) (p : (site n).has f)
    (k : (Support.thetaSystem n).active f) (x : (N.atShape Q.shape).X a) :
    (N.pull f p).val _ x = total N Q x := by
  cases thetaGlobeActiveEq n (topGlobe n).globe k Q.active
  rfl

theorem total_disk (x : (headLayer N).X a) : total N (Profile.disk n) x = x :=
  (total_of_active (N := N) (Q := Profile.disk n) _ ((site n).unit _) ((Support.thetaSystem n).active_id _) x).symm.trans (N.unit x)

end Native
end
end WeakUnits.Cells
