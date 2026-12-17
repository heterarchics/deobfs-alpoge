import Proofs.irreducibility_framework
import Proofs.minkowski_lattice_bounds
import Proofs.bounded_submodule_scaling
set_option autoImplicit false

namespace ideal_saturation_main_theorems
open NumberField derivation_frame_existence

theorem auxiliary_data_implies_matrix_reduction : auxiliary_data_spectral_sl2_analytic → ideal_divisibility_and_approximation → matrix_reduction_with_bounded_multiplier := by
  intro o pointwise_eq_of_set_family N r
  obtain ⟨c₀, h⟩ := pointwise_eq_of_set_family r
  refine ⟨c₀ ^ N + c₀ * N + c₀ + 2, fun K _ _ hr M D g norm_quotient_bound hg => ?_⟩
  generalize hc : c₀ ^ N + c₀ * N + c₀ + 2 = c
  have d := minkowski_lattice_bounds_2.discr_abs_ge_one K
  have q := Nat.zero_le (c₀ ^ N)
  have q' := Nat.zero_le (c₀ * N)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast norm_quotient_bound
  obtain ⟨h1, h2⟩ := h K hr (D ^ 2) (Nat.pow_pos norm_quotient_bound)
  obtain ⟨γ, t, t0, t1, a, b⟩ := bounded_generator_gl_scaling.from_avg o.valuation_facts g norm_quotient_bound (bounded_growth_embeddings (c₀ * (D ^ 2 : ℕ) * |(discr K : ℝ)| ^ c₀))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ?_, fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  · rw [mul_pow, ← pow_mul, ← Nat.cast_pow]
    exact minkowski_lattice_bounds_2.up d (by omega) (by omega)
  · rw [mul_pow, ← mul_assoc, Nat.cast_pow]
    exact mul_le_mul (minkowski_lattice_bounds_2.up D1 (by omega) (by omega)) (pow_le_pow_right₀ d (by omega)) (by positivity) (by positivity)

end ideal_saturation_main_theorems
