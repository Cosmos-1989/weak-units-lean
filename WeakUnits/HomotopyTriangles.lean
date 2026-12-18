module
public import WeakUnits.TranslationAction

@[expose] public section

/-! # Parametrized triangles with faces specified up to homotopy -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Translation
open Arc (fibre)
open Coordinates (joint)
variable {p : Map X A} {q r : Map X B} {u v : A.obj 0}

theorem closed_homotopy {U : Sub Y} (k : ComponentsOf.Closed U)
    {f g : Map X U.toSimp} (e : Homotopic (f.thenMap U.incl) (g.thenMap U.incl)) :
    Homotopic f g := by
  let j : Map X (full X).toSimp := ⟨fun t => ⟨t,trivial⟩,fun _ _ => rfl⟩
  have u : ComponentsOf.Preserves (f.thenMap U.incl) (full X) U := fun {_} {t} _ =>
    (f.app t).property
  have v : ComponentsOf.Preserves (g.thenMap U.incl) (full X) U := fun {_} {t} _ =>
    (g.app t).property
  exact (ComponentsOf.homotopic e k u v).pre j

structure Faces (X A : Simp) where
  fst : Map X A
  snd : Map X A
  out : Map X A

namespace Faces
variable {F : Faces X A} {G : Faces Y B}
variable {f g h : Map K A} {u v w : Map K B}

def Forms (F : Faces X A) (f g h : Map K A) :=
  ∃ t : Map K X, Homotopic (t.thenMap F.fst) f ∧ Homotopic (t.thenMap F.snd) g ∧
    Homotopic (t.thenMap F.out) h

structure Square (F : Faces X A) (G : Faces Y B) (m : Map X Y) (e : Map A B) : Prop where
  fst : Homotopic (m.thenMap G.fst) (F.fst.thenMap e)
  snd : Homotopic (m.thenMap G.snd) (F.snd.thenMap e)
  out : Homotopic (m.thenMap G.out) (F.out.thenMap e)

theorem Forms.map {m : Map X Y} {e : Map A B}
    (a : F.Forms f g h) (d : Square F G m e) (l : Homotopic (f.thenMap e) u)
    (r : Homotopic (g.thenMap e) v) (s : Homotopic (h.thenMap e) w) : G.Forms u v w := by
  obtain ⟨t,b,c,p⟩ := a
  exact ⟨t.thenMap m,(d.fst.pre t).trans ((b.post e).trans l),
    (d.snd.pre t).trans ((c.post e).trans r),(d.out.pre t).trans ((p.post e).trans s)⟩

theorem Forms.pre (a : F.Forms f g h) (b : Map L K) :
    F.Forms (b.thenMap f) (b.thenMap g) (b.thenMap h) := by
  obtain ⟨t,l,r,s⟩ := a
  exact ⟨b.thenMap t,l.pre b,r.pre b,s.pre b⟩
end Faces

end Translation
end WeakUnits.Pasting
