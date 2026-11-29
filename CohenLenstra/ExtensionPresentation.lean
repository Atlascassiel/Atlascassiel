import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Prod

/-!
# An abelian extension constructed from its relations

Let s present the relations of an abelian group G on a group L of
generators. For a map c from the relation group to E, quotient L × E by
the pairs (s z, -c z). If s is injective, E embeds and is exactly the
kernel of the map to G. The chosen lifts of the generators recover c.
-/

namespace Syxtek.CohenLenstra.ExtensionPresentation

variable {L G E : Type*} [AddCommGroup L] [AddCommGroup G] [AddCommGroup E]

abbrev Middle (s : L →+ L) (c : L →+ E) := (L × E) ⧸ (s.prod (-c)).range

def includeKernel (s : L →+ L) (c : L →+ E) : E →+ Middle s c :=
  (QuotientAddGroup.mk' _).comp (AddMonoidHom.inr L E)

def liftGenerators (s : L →+ L) (c : L →+ E) : L →+ Middle s c :=
  (QuotientAddGroup.mk' _).comp (AddMonoidHom.inl L E)

theorem lift_relation (s : L →+ L) (c : L →+ E) (z : L) :
    liftGenerators s c (s z) = includeKernel s c (c z) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨z, ?_⟩
  change (s z,-c z) = ((s z,0) : L × E) - (0,c z)
  simp

theorem includeKernel_injective (s : L →+ L) (hs : Function.Injective s) (c : L →+ E) :
    Function.Injective (includeKernel s c) := by
  have trivial (a : E) (ha : includeKernel s c a = 0) : a = 0 := by
    obtain ⟨z,hz⟩ := (QuotientAddGroup.eq_zero_iff (N := (s.prod (-c)).range) (0,a)).mp ha
    have hz0 : z = 0 := hs ((congrArg Prod.fst hz).trans (map_zero s).symm)
    have he : -c z = a := congrArg Prod.snd hz
    simpa only [hz0,map_zero,neg_zero] using he.symm
  intro a b hab
  apply sub_eq_zero.mp
  apply trivial
  rw [map_sub,hab,sub_self]

def projection (f : L →+ G) (s : L →+ L) (hf : s.range ≤ f.ker) (c : L →+ E) :
    Middle s c →+ G :=
  QuotientAddGroup.lift _ (f.comp (AddMonoidHom.fst L E)) (by
    rintro _ ⟨z,rfl⟩
    exact hf ⟨z,rfl⟩)

theorem projection_surjective (f : L →+ G) (hf : Function.Surjective f) (s : L →+ L)
    (hs : s.range ≤ f.ker) (c : L →+ E) : Function.Surjective (projection f s hs c) := by
  intro g
  obtain ⟨l,hl⟩ := hf g
  exact ⟨liftGenerators s c l,hl⟩

theorem ker_projection (f : L →+ G) (s : L →+ L) (h : s.range = f.ker) (c : L →+ E) :
    (projection f s h.le c).ker = (includeKernel s c).range := by
  ext x
  obtain ⟨⟨l,a⟩,rfl⟩ := QuotientAddGroup.mk'_surjective (s.prod (-c)).range x
  constructor
  · intro hx
    have hl : l ∈ f.ker := hx
    obtain ⟨t,ht⟩ := h.ge hl
    subst l
    refine ⟨a+c t, ?_⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨-t, ?_⟩
    change (s (-t),-(c (-t))) = ((0,a+c t) : L × E) - (s t,a)
    ext <;> simp [add_sub_cancel_left]
  · rintro ⟨a,ha⟩
    rw [← ha]
    change f 0 = 0
    exact map_zero f

end Syxtek.CohenLenstra.ExtensionPresentation
