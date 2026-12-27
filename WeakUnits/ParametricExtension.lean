module
public import WeakUnits.RezkLocalization

@[expose] public section

/-! # Direct relative extension tests on bisimplicial sets -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
namespace Universal
open CSS (row spine walking origin)
variable {A B : Space.{u} 1} {D : Space.{v} 1} {Z : Space.{1} 1}
    {T : Space.{0} 0} {C : Ordinary.Relative.{1,0}}

abbrev Param (A : Space.{u} 1) (T : Space.{0} 0) := prod A (vert 1 T)

def face (A : Space.{u} 1) (U : Part T) : Hom (Param A U.obj) (Param A T) :=
  ⟨fun x => (x.1,x.2.val),fun _ _ _ => rfl⟩

def tensorMap (i : Hom A D) (T : Space.{0} 0) : Hom (Param A T) (Param D T) :=
  ⟨fun x => (i.app x.1,x.2),fun b s x => Prod.ext (i.nat b s x.1) rfl⟩

def Extension (i : Hom A D) (Z : Space.{1} 1) :=
  ∀ {T : Space.{0} 0} (U : Part T) (a : Hom (Param D U.obj) Z) (b : Hom (Param A T) Z),
    (tensorMap i U.obj).comp a = (face A U).comp b →
    ∃ w : Hom (Param D T) Z, (face D U).comp w = a ∧ (tensorMap i T).comp w = b

def Target (Z : Space.{1} 1) :=
  (∀ {B : Space.{0} 1} (U : Part B) (j : Fin 2) (a : Hom (tube U j).obj Z),
    ∃ v : Hom (cylinder B) Z, (incl _).comp v = a) ∧
  (∀ m, Extension (incl (spine m)) Z) ∧ Extension (incl origin) Z

def Coherent (Z : Space.{1} 1) (x : Z.pt (1,()) 0) :=
  ∃ g : Hom walking Z, g.app (p := (1,())) (k := 0) id = x

theorem enclose_inj {f g : Hom (Param A T) Z} (e : enclose f = enclose g) : f = g :=
  (unpack_enclose _).symm.trans ((congrArg unpack e).trans (unpack_enclose _))

theorem enclose_face (f : Hom (Param A T) Z) (U : Part T) :
    enclose ((face A U).comp f) = (incl U).comp (enclose f) := rfl

theorem enclose_tensor (f : Hom (Param D T) Z) (i : Hom A D) :
    enclose ((tensorMap i T).comp f) = (enclose f).comp (restrict i Z) := rfl

theorem extension (i : Hom A D) : Extension i Z ↔ Trivial (restrict i Z) := by
  constructor
  · intro h t _ a b e
    obtain ⟨w,l,r⟩ := h t.face (unpack a) (unpack b) (congrArg unpack e)
    exact ⟨enclose w,(congrArg enclose l).trans (enclose_unpack _),
      (congrArg enclose r).trans (enclose_unpack _)⟩
  intro h T U a b e
  obtain ⟨w,l,r⟩ := h ⟨T,U⟩ trivial (enclose a) (enclose b) (congrArg enclose e)
  exact ⟨unpack w,(congrArg unpack l).trans (unpack_enclose _),
    (congrArg unpack r).trans (unpack_enclose _)⟩

theorem target : Target Z ↔ CSS.Complete Z := by
  rw [CSS.tests]
  constructor
  · rintro ⟨h,g,t⟩
    refine ⟨?_,fun m => (extension _).mp (g m),(extension _).mp t⟩
    rintro _ ⟨B,U,j,rfl⟩ a b _
    obtain ⟨v,e⟩ := h U j a
    exact ⟨v,e,rfl⟩
  rintro ⟨h,g,t⟩
  exact ⟨fun U j => h.tube U j,fun m => (extension _).mpr (g m),(extension _).mpr t⟩

end Universal

end MG

end
end WeakUnits.Rezk.Kan
