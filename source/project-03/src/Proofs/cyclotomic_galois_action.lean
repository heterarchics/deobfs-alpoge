import Proofs.padic_roots_of_unity_norm
import Proofs.period_matrix_divisibility

namespace kz_exponential_property.euclidean_plane

open NumberField galois_stabilizer_arithmetic
variable {K : intermediate_field_Q_galois_stabilizer_arithmetic}
variable [NumberField K] {w : rule_entry K}

theorem cyclotomic_galois_action_on_roots (E : padic_data w) {N q : ℕ} (hw : ¬ derivation_structure_standard_etale_charts w N) {g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic} (hg : p_adic_power_condition E.e q g)
    {z : algebraic_closure_Q_galois_stabilizer_arithmetic} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.divisibility_iff_dvd, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (padic_norm_roots_of_unity.root_of_unity_norm_one_padic_norm_roots_of_unity hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (padic_norm_roots_of_unity.distinct_roots_of_unity_separated_padic_norm_roots_of_unity hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ : Representation R (stabilizer_of_intermediate_field K) M}
end kz_exponential_property.euclidean_plane
