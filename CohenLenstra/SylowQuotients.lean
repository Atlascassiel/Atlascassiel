import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Restricting quotients of an abelian group to its Sylow subgroup

Every map to a finite p-group kills a complement of the p-Sylow
subgroup. Restriction is a bijection on homomorphisms and preserves
surjectivity. Thus ordinary quotient counts can use the full class group.
-/

namespace Syxtek.CohenLenstra

theorem card_surjections_sylow (p : ℕ) [Fact p.Prime] {A B : Type*}
    [CommGroup A] [Finite A] [Group B] [Finite B] (P : Sylow p A) (hB : IsPGroup p B) :
    Nat.card {f : A →* B // Function.Surjective f} =
      Nat.card {g : P →* B // Function.Surjective g} := by
  classical
  obtain ⟨K,hK⟩ := Subgroup.exists_right_complement'_of_coprime P.card_coprime_index
  let u := hK.QuotientMulEquiv
  let r : A →* P := u.toMonoidHom.comp (QuotientGroup.mk' K)
  have hr (x : P) : r x = x := by
    change u ((x : A) : A ⧸ K) = x
    apply u.symm.injective
    rw [u.symm_apply_apply]
    rfl
  obtain ⟨j,hj⟩ := hB.exists_card_eq
  have cop : (Nat.card K).Coprime (Nat.card B) := by
    rw [← hK.symm.index_eq_card,hj]
    exact (Fact.out : p.Prime).coprime_pow_of_not_dvd P.not_dvd_index
  have kills (f : A →* B) (y : K) : f y = 1 := by
    have hpow : (f (y : A))^(Nat.card K) = 1 := by
      change ((f.comp K.subtype) y)^(Nat.card K) = 1
      rw [← map_pow,pow_card_eq_one',map_one]
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
      (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_natCard _))
  let restrict (f : A →* B) := f.comp P.toSubgroup.subtype
  have inj : Function.Injective restrict := by
    intro f g h
    ext a
    obtain ⟨⟨x,y⟩,rfl⟩ := hK.2 a
    change f ((x : A)*(y : A)) = g ((x : A)*(y : A))
    rw [map_mul,map_mul,kills f,kills g]
    exact congrArg (fun v : P →* B => v x * 1) h
  have onto : Function.Surjective restrict := by
    intro g
    refine ⟨g.comp r,MonoidHom.ext fun x => ?_⟩
    exact congrArg g (hr x)
  let e := Equiv.ofBijective restrict ⟨inj,onto⟩
  apply Nat.card_congr (Equiv.subtypeEquiv e (fun f => ?_))
  constructor
  · intro hf b
    obtain ⟨a,ha⟩ := hf b
    obtain ⟨⟨x,y⟩,rfl⟩ := hK.2 a
    change f ((x : A)*(y : A)) = b at ha
    rw [map_mul,kills f,mul_one] at ha
    exact ⟨x,ha⟩
  · intro hf b
    obtain ⟨x,hx⟩ := hf b
    exact ⟨(x : A),hx⟩

end Syxtek.CohenLenstra
