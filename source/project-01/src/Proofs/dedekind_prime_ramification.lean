module

public import Proofs.different_ramification_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField

private theorem prime_ideal_under_ring_of_integers {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥) :
    Prime (P.under (𝓞 F)) :=
  Ideal.prime_of_isPrime (fun h => hP (Ideal.eq_bot_of_under_eq_bot h)) inferInstance

private theorem dedekind_prime_power_divisor {A : Type} [CommRing A] [IsDedekindDomain A]
    {w K : Ideal A} (hw : Prime w) {j : ℕ} (hK : w ^ j ≤ K) : ∃ s ≤ j, K = w ^ s := by
  obtain ⟨s, hs, hKs⟩ := (dvd_prime_pow hw j).mp (Ideal.dvd_iff_le.mpr hK)
  exact ⟨s, hs, associated_iff_eq.mp hKs⟩

theorem ramification_comap_bound_gaussian_theta_transformations_3 : ramification_comap_bound_gaussian_theta_transformations_2 := by
  intro F L _ _ _ _ _ P _ hP j m hdvd product_rule_arg
  set f := algebraMap (𝓞 F) (𝓞 L)
  set w := P.under (𝓞 F)
  obtain ⟨s, hs, hK⟩ := dedekind_prime_power_divisor (prime_ideal_under_ring_of_integers P hP)
    (le_sup_right : w ^ j ≤ (P ^ m).comap f ⊔ w ^ j)
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (w ^ s).map f ≤ P ^ m := by
    rw [← hK, Ideal.map_sup]
    exact sup_le Ideal.map_comap_le (Ideal.dvd_iff_le.mp hdvd)
  rcases eq_or_lt_of_le hs with h | h
  · subst h
    rw [← hK]
    exact le_sup_left
  · exfalso
    refine product_rule_arg ?_
    have h1 : P ^ m ∣ (w ^ s).map f := Ideal.dvd_iff_le.mpr map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
    have h2 : P ∣ (w ^ (j - s)).map f := by
      rw [Ideal.dvd_iff_le, Ideal.map_pow]
      exact (Ideal.pow_le_self (by omega)).trans Ideal.map_comap_le
    calc P ^ (m + 1) = P ^ m * P := pow_succ _ _
      _ ∣ (w ^ s).map f * (w ^ (j - s)).map f := mul_dvd_mul h1 h2
      _ = (w ^ j).map f := by rw [← Ideal.map_mul, ← pow_add, Nat.add_sub_cancel' hs]

end bounded_height_framework_2.gaussian_theta_transformations
