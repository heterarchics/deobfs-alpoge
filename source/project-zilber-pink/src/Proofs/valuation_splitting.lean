import Proofs.weight_space_norm_bounds
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
open L (parabolic_automorphism_structure)
section gen
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {v : Val K}
end gen
section h_section_46
variable {l : ℕ} [Fact l.Prime]
end h_section_46
section M_of
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)
end M_of
section h_section_19
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)
end h_section_19
section section_scope_3
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)
end section_scope_3
section section_open_2
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)
end section_open_2
theorem valuation_splitting_from_sc_class [fast_growing_bounds_algebraic.T.Sc] (hG : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.axiom_set_for_main_theorem) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.step_2_commutator_property := by
  intro c
  obtain ⟨shifted_distance_log_sum_bound, h_obtained_16⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * shifted_distance_log_sum_bound + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : spectral_decomposition_property_weight_decomposition_proximity L l β shifted_distance_log_sum_bound c := h_obtained_16 n L ℚ_[l] (p_adic_val l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := l_pow_at_least_one β
  have e1 : (l : ℝ) ^ (4 * a + (2 * shifted_distance_log_sum_bound + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * shifted_distance_log_sum_bound + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * shifted_distance_log_sum_bound + 3) * β) = ((l : ℝ) ^ β) ^ (2 * shifted_distance_log_sum_bound + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := commutator_valuation_triple d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact matrix_norm_bound_monotone h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', vector_norm_bound_monotone h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact vector_norm_bound_monotone (valuation_bound_transfer_weight_decomposition_proximity d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))
end almost_complex_lattice_automorphic.weight_decomposition_proximity
