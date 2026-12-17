module

public import Proofs.siegel_lemma_conditions
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.crt_equipollide_lift
public import Proofs.cone_distance_identity
public import Proofs.weighted_prime_exception_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant.probabilistic_independence_bounds

def _root_.additive_combinatorics_sieve.sieve_parameter_context.halve_tau (sc : sieve_parameter_context) : sieve_parameter_context where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := sc.e
  τ := sc.τ / 2
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := sc.n_at_least_one
  log_bound_34 := sc.log_bound_34
  sc_T_lower_bound := sc.sc_T_lower_bound
  t_upper_bound := sc.t_upper_bound
  chain_edge_lengths_positive := sc.chain_edge_lengths_positive
  linear_log_cubic_bound := sc.linear_log_cubic_bound
  tau_positive_2 := by have := sc.tau_positive_2; positivity
  tau_le_bound_2 := by have := sc.tau_positive_2; have := sc.tau_le_bound_2; linarith
  scale_bound := sc.scale_bound

def _root_.additive_combinatorics_sieve.sieve_parameter_context.double_halve_tau (sc : sieve_parameter_context) : sieve_parameter_context := sc.halve_tau.halve_tau

theorem relaxed_siegel_lemma_conditions.beta_T_bounds {c : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h : ℝ} (hs : relaxed_siegel_lemma_conditions c B x sc h) (g : Parameters)
    (hβ : g.β = h) (hK : (g.K : ℝ) ≤ sc.T) (k_eta_bound_2 : Real.exp (g.K * g.η) ≤ sc.T) (m : ℕ) (h1 : 1 ≤ m)
    (hm : m ≤ sc.n) : main_hypothesis_bundle_main_sieve_estimate c (sc.sieve_truncate_n m h1 hm) g := by
  subst hβ
  exact ⟨⟨hs.linear_log_cubic_bound, hs.h_inv_le_tau⟩, hK, k_eta_bound_2, hs.t_pow_le_h, hs.lower_endpoint_bound, hs.scale_bound, hs.lo_is_nat_floor, hs.thin, hs.Y_sandwich_bound⟩

theorem _root_.additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.exists_J_prime_same_Y (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc q a) (m : ℕ) (h1 : 1 ≤ m) (hm : m < sc.n) (ha : decreasing_truncated_sequence_prop m a) (hY : 4 ≤ sc.Y) :
    ∃ J' : w.field_sieve_data (sc.sieve_truncate_n m h1 hm.le).double_halve_tau q a, J'.Y = J.Y := by
  have hτ := sc.tau_positive_2
  have log_height_nonneg : (0 : ℝ) ≤ sc.Y := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have height_product_bound_height_invariance_and_dependence : 10 * sc.Y ^ sc.n ≤ sc.τ * q := J.hat
  have power_inequality_2 : 4 * sc.Y ^ m ≤ sc.Y ^ sc.n := by
    obtain ⟨d, hd⟩ : ∃ d, sc.n = m + 1 + d := ⟨sc.n - m - 1, by omega⟩
    rw [hd, pow_add, pow_succ]
    have h1 : 1 ≤ sc.Y ^ d := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ sc.Y ^ m := pow_nonneg log_height_nonneg m
    have h3 : 4 * sc.Y ^ m ≤ sc.Y ^ m * sc.Y := by nlinarith
    have h4 : sc.Y ^ m * sc.Y ≤ sc.Y ^ m * sc.Y * sc.Y ^ d := le_mul_of_one_le_right (mul_nonneg h2 log_height_nonneg) h1
    linarith
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩, ha, J.le_one, J.supp, ?_,
    J.log_q_le_t⟩, rfl⟩
  · have h := J.names X hX
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
    obtain ⟨E', h_k_exists_2, h_main_bound_3⟩ := spectral_character_approximation.crt_equiv_equipollide_lift.lift_equipollide_to_higher_power hX P hm.le hE
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h_find_spec : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag _
    have h_sum_bound_3 : 2 * (sc.τ / 2 / 2) + 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
      have h3 : 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 3 * sc.τ / 10 := by
        rw [div_le_iff₀ hq]
        nlinarith
      linarith
    have h_inclusion_matrix : exceptional_set_density_prop sc.τ E' (lift_vec_to_O X) := h_k_exists_2.mono h_sum_bound_3
    have hd := hQ E' h_inclusion_matrix
    have hcone : w.parallel_set P sc.n a E' = w.parallel_set P m a E := by
      unfold main_construction_data_additive_combinatorics_sieve.parallel_set
      split_ifs with h7
      · rw [(Cone.cone_level_compatibility (w.sys P h7) ha hm.le h_inclusion_matrix.unit_interval_measure).2]
        rw [show (residual_map (P : ℕ) m ∘ E') = E from funext h_main_bound_3]
      · rfl
    rw [hcone] at hd
    exact hd
  · show 10 * sc.Y ^ m ≤ sc.τ / 2 / 2 * q
    nlinarith

theorem _root_.additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.exists_J_prime_halved (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (J : w.field_sieve_data (sc.sieve_truncate_n m h1 hm) q a) (ha : decreasing_truncated_sequence_prop m a)
    (height_product_bound_height_invariance_and_dependence : 10 * sc.Y ^ sc.n ≤ sc.τ / 2 * q) : ∃ J' : w.field_sieve_data sc.halve_tau q a, J'.Y = J.Y := by
  have hτ := sc.tau_positive_2
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩,
    Cone.cone_monotonicity_and_distance_bounds.property_upward_closed ha hm, J.le_one, J.supp, height_product_bound_height_invariance_and_dependence, J.log_q_le_t⟩, rfl⟩
  have h := J.names X hX
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
  have h_disjoint_surj_4 : exceptional_set_density_prop sc.τ (fun ω => residual_map (P : ℕ) m (E ω)) (lift_vec_to_O X) := by
    refine ⟨lift_reduction_interpolation.zmod_reduction_preserves_property hm hE.unit_interval_measure, le_trans (modular_update_probability.entropy_monotone_in_event ?_) (le_trans hE.2 (by show sc.τ / 2 ≤ sc.τ; linarith))⟩
    intro ω kernel_nonzero_2 heq
    apply kernel_nonzero_2
    simp only [slice_by_fixed_q] at heq ⊢
    rw [heq]
    exact of_integer_cast hm _
  have hd := hQ _ h_disjoint_surj_4
  have hcone : w.parallel_set P sc.n a E = w.parallel_set P m a (fun ω => residual_map (P : ℕ) m (E ω)) := by
    unfold main_construction_data_additive_combinatorics_sieve.parallel_set
    split_ifs with h7
    · rw [(Cone.cone_level_compatibility (w.sys P h7) ha hm hE.unit_interval_measure).2]
      rfl
    · rfl
  show dist (w.A.field_map P (J.Y X)) (w.parallel_set P sc.n a E) ≤ sc.e
  rw [hcone]
  exact hd


theorem mirror_pair_structure.Z_F_property {c : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h h' : ℝ} (hs : mirror_pair_structure (c + 1) B x sc h) (hx : 1 ≤ x)
    (norm_le_one_2 : h / 3 ≤ h') (h_infimum : h' ≤ h) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) :
    relaxed_siegel_lemma_conditions c B x (sc.sieve_truncate_n m h1 hm).double_halve_tau h' := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_continuous_3 : sc.T ^ c ≤ sc.T ^ (c + 1) := pow_le_pow_right₀ analytic_approx (Nat.le_succ c)
  have h_t_pos_2 : 0 < sc.T ^ c := by positivity
  have hh : sc.T ^ (c + 1) ≤ h := hs.t_pow_le_h
  have boolean_component_adm : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ analytic_approx
  have h_nonneg_7 : 0 < h := by linarith
  have h_pos_h : 0 < h' := by linarith
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) analytic_approx
  have hmono : (h' * sc.T) ^ c ≤ (h * sc.T) ^ (c + 1) :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_infimum (by linarith)) c).trans
      (pow_le_pow_right₀ h_mem_t (Nat.le_succ c))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show x ^ c ≤ sc.T
    exact (pow_le_pow_right₀ hx (Nat.le_succ c)).trans hs.sc_T_lower_bound
  · show m ≤ ⌈x⌉₊
    exact hm.trans hs.n_eq.le
  · show sc.e ≤ (sc.T ^ c)⁻¹
    exact hs.linear_log_cubic_bound.trans (inv_anti₀ h_t_pos_2 h_continuous_3)
  · show h'⁻¹ ≤ sc.τ / 2 / 2
    have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) norm_le_one_2
    have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
    have h5 : 0 < h⁻¹ := inv_pos.mpr h_nonneg_7
    have reduction_coordinate_height_dichotomy := hs.t_bound
    have h7 : 100 * h⁻¹ ≤ 100 * sc.T * h⁻¹ := by nlinarith
    linarith
  · show sc.T ^ c ≤ h'
    have h7 : sc.T ^ (c + 1) = sc.T ^ c * sc.T := pow_succ _ _
    nlinarith
  · show (h' * sc.T) ^ c ≤ sc.lo
    exact hmono.trans hs.lower_endpoint_bound
  · show (h' * sc.T) ^ c ≤ sc.ω.Λ
    exact hmono.trans hs.scale_bound
  · exact hs.lo_is_nat_floor
  · show sc.ω.frame_prop_condition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
    intro P hP
    obtain ⟨ha, hb⟩ := hs.thin P hP
    refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
    linarith [inv_anti₀ h_t_pos_2 h_continuous_3]
  · exact hs.Y_sandwich_bound
  · exact hs.log_y_bound_4
  · show (h' * sc.T) ^ c ≤ sc.G
    exact hmono.trans hs.threshold_bound_5
  · show sc.G ^ c ≤ sc.ω.Λ
    have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.t_upper_bound]
    exact (pow_le_pow_right₀ hG (Nat.le_succ c)).trans hs.sieve_bound_2


theorem mirror_pair_structure.scale_bound_from_height {c : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h h' : ℝ} (hs : mirror_pair_structure (c + 1) B x sc h)
    (norm_le_one_2 : h / 3 ≤ h') : sc.T * h'⁻¹ ≤ sc.τ / 2 / 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have boolean_component_adm : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ analytic_approx
  have h_nonneg_7 : 0 < h := by linarith [hs.t_pow_le_h]
  have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) norm_le_one_2
  have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
  have h5 : 0 < h⁻¹ := inv_pos.mpr h_nonneg_7
  have reduction_coordinate_height_dichotomy := hs.t_bound
  have z_sub_x_ne_zero : sc.T * h'⁻¹ ≤ sc.T * (3 * h⁻¹) := by rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
  nlinarith

def _root_.additive_combinatorics_sieve.sieve_parameter_context.update_scale_record (sc : sieve_parameter_context) (e' : ℝ) (h0 : 0 < e') (h1 : e' ≤ 1 / sc.T)
    (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ) : sieve_parameter_context where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := e'
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := sc.n_at_least_one
  log_bound_34 := sc.log_bound_34
  sc_T_lower_bound := sc.sc_T_lower_bound
  t_upper_bound := sc.t_upper_bound
  chain_edge_lengths_positive := h0
  linear_log_cubic_bound := h1
  tau_positive_2 := sc.tau_positive_2
  tau_le_bound_2 := h2
  scale_bound := h3

theorem mirror_pair_structure.update_scale_record {c : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h : ℝ} (hs : mirror_pair_structure c B x sc h) (e' : ℝ) (h0 : 0 < e')
    (h1 : e' ≤ 1 / sc.T) (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ)
    (he : e' ≤ (sc.T ^ c)⁻¹) : mirror_pair_structure c B x (sc.update_scale_record e' h0 h1 h2 h3) h :=
  ⟨hs.sc_T_lower_bound, hs.n_eq, he, hs.h_inv_le_tau, hs.t_bound, hs.t_pow_le_h, hs.lower_endpoint_bound, hs.scale_bound, hs.lo_is_nat_floor, hs.thin, hs.Y_sandwich_bound,
    hs.log_y_bound_4, hs.threshold_bound_5, hs.sieve_bound_2⟩

end spectral_character_approximation
