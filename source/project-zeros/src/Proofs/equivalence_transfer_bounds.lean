module
public import Proofs.sieve_weighted_indicator
public import Proofs.equidistribution_error_bound
public import Proofs.crt_fiber_bijection
public import Proofs.reduction_mod_p_approximation
public import Proofs.pointwise_sum_distance
public import Proofs.linear_bound_transfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

namespace power_decay_inequality

theorem error_term_def {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    4 * o + 2 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have cast_expansion_eq : (8 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (8 : ℝ) ^ 6 ≤ 10 ^ 6).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos valuation_subring_integral _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast valuation_subring_integral.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast valuation_subring_integral.le]; congr 1; norm_num
  have reduction_coordinate_height_dichotomy : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast valuation_subring_integral.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have a_le_bound : a ≤ 1 / 8 := by
    by_contra hc
    push_neg at hc
    have h1 : (1 / 8 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have h_coeff_eq_5 : 1 / T ≤ (1 / 8 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) cast_expansion_eq
    linarith
  rw [h2]
  rw [h3] at ho
  have hsq : 0 ≤ a ^ 2 := by positivity
  have hb : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
  have ceiling_quotient_formula : a ^ 2 * a ≤ a ^ 2 * (1 / 8) := mul_le_mul_of_nonneg_left a_le_bound hsq
  have degree_formula_local_embedding_approximation : a ^ 2 * (a * a ^ 3) ≤ a ^ 2 * (1 / 8 * 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul a_le_bound hb (by positivity) (by norm_num)) hsq
  have eval_rename_sum_inr_eq_aeval_map : a ^ 3 = a ^ 2 * a := by ring
  have nonzero_weight_existence_main_implication_chains_2 : a ^ 6 = a ^ 2 * (a * a ^ 3) := by ring
  have : 2 / T = 2 * a ^ 6 := by rw [← reduction_coordinate_height_dichotomy]; ring
  nlinarith

end power_decay_inequality

theorem le_implies_zero_bound (hT : zmod_equidistribution_main.sieve_condition sc) {τ' : ℝ} (hτ : 0 < τ') (h_tendsto_5 : τ' ≤ sc.τ)
    (h_derivation_in : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_l_bound : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : approximation_data_field_sieve_construction w (∀ α, ZMod (Q α))} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le zmod_shift_add ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_xi_in_r : matrix_word_data.shift_invariance_bounds ξ sc.G sc.G o) (hyR : matrix_word_data.shift_invariance_bounds y sc.G sc.G o)
    {core_prime_bound yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_in_subalgebra : ∀ P, Eqv (core_prime_bound P)) (h_y_witness : ∀ P, Eqv (yp P)) (hξ : approximation_condition_sieve_approximation sc τ' ξ core_prime_bound ε) (hy : approximation_condition_sieve_approximation sc τ' y yp ε) :
    sc.ω.weight_exception_sum_bound (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 1) fun P => approx_pair_shift_probabilistic_independence_bounds_2 (δ + 4 * ε + 4 * o + zmod_equidistribution_main.sieve_decay_power sc 1) (core_prime_bound P) (yp P) := by
  classical
  have he : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := exists_independent_rename ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : product_finite_type => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : product_finite_type → ∀ α, ZMod (Q α) := fun o => (Z o).1 with normalized_cross_term
  set X : product_finite_type → ∀ α, ZMod (q α) := fun o => (Z o).2 with h_deriv_continuous
  have h_mul_le_16 : uniform_random_variable fun o => (A o, X o) := one_point_weighted_sum_probabilistic_independence_bounds
  have hA : uniform_random_variable A := indep_fst h_mul_le_16
  have hX : uniform_random_variable X := pair_independent_snd h_mul_le_16
  have hA' : uniform_random_variable fun o => zmod_shift_add (A o) (X o) := (zmod_crt_projection_bijections.decompose_and_bound_collisions 1 h_mul_le_16).1
  have zero_character_bounded_denominator := hle.2 A X h_mul_le_16
  have h_o_nonneg : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := h_xi_in_r A hA
    exact dist_nonneg.trans hz
  have h_mem_6 := power_decay_inequality.error_term_def hT.1 ho
  have hM := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω
    (equidistribution_error_bound.approximation_error_bound_equidistribution_error_bound h_in_subalgebra hξ) (equidistribution_error_bound.approximation_error_bound_equidistribution_error_bound h_y_witness hy)) (reduction_mod_p_approximation.reduction_mod_p_approximation_2 (h_xi_in_r A hA) (hyR X hX)))
    (reduction_mod_p_approximation.reduction_mod_p_approximation_2 (h_xi_in_r _ hA') (hyR X hX))
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω hM ?_ ?_
  · rw [he]
    have h2 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  rintro P h_weighted_homog_sum ⟨⟨⟨g1, g2⟩, r1⟩, r2⟩
  obtain ⟨-, E_le_A, combined_approximation_property_number_theoretic_transfer, h_idempotent, subalgebra_le_e, h_eval_ne_prob, h_intro_39⟩ := zmod_crt_projection_bijections.decompose_and_bound_collisions ((P : ℕ) ^ sc.n) h_mul_le_16
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P h_weighted_homog_sum).2
  have hm0 : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag _
  have analytic_approx : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_ramification_tower : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.linear_log_cubic_bound]
  have hτ1 : τ' ≤ 1 := h_tendsto_5.trans (sc.tau_le_bound_2.trans (pow_le_one₀ (div_nonneg sc.chain_edge_lengths_positive.le (by linarith)) h_ramification_tower))
  have h_res_eq_zero : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_log_height_nonneg_2 : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_q_le_q_4 : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [h_log_height_nonneg_2 α])
  have integrality_iff_real_cast : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (h_res_eq_zero α)]; nlinarith [hq α]
  have h_m_ne_zero_2 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (h_res_eq_zero α) (h_q_le_q_4 α)).trans (integrality_iff_real_cast α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [h_log_height_nonneg_2 α])]; nlinarith [hQ α]
  refine independent_family_pair_2.equivalence_distance_bound (h_in_subalgebra P) (h_y_witness P) h_idempotent ?_
  have d1 := g1 _ hA' _ (independent_family_pair_2.pairwise_indep_sum h_idempotent) fun α => (h_intro_39 α).trans (by linarith [h_m_ne_zero_2 α, integrality_iff_real_cast α, hwr α])
  have d2 := g1 A hA E_le_A (indep_fst h_idempotent) fun α => (subalgebra_le_e α).trans (by linarith [h_m_ne_zero_2 α, integrality_iff_real_cast α])
  have d3 := g2 X hX combined_approximation_property_number_theoretic_transfer (pair_independent_snd h_idempotent) fun α => (h_eval_ne_prob α).trans (by linarith [integrality_iff_real_cast α])
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : dist (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂ y.Y X)) (w.A.field_map P (ξ.Y A ⊞₂ y.Y X)) ≤ δ :=
    (w.dist_nonexpanding_under P _ _).trans (by rw [dist_comm]; exact zero_character_bounded_denominator)
  rw [← (w.core P).core_map_is_isometry.dist_eq, Core.additive_probabilistic_independence_bounds, Core.additive_probabilistic_independence_bounds]
  set a' := w.A.field_map P (ξ.Y fun o => zmod_shift_add (A o) (X o))
  set a := w.A.field_map P (ξ.Y A)
  set b := w.A.field_map P (y.Y X)
  set i' := (w.core P).core_morphism_map (core_prime_bound P fun o => E_le_A o + combined_approximation_property_number_theoretic_transfer o)
  set i := (w.core P).core_morphism_map (core_prime_bound P E_le_A)
  set j := (w.core P).core_morphism_map (yp P combined_approximation_property_number_theoretic_transfer)
  have u1 := normed_smul_metric_space.op_lipschitz i' j a' b
  have primrec_snd_unpair := normed_smul_metric_space.op_lipschitz a b i j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have matrix_divisibility_implies_subspace_preservation : dist j b = dist b j := dist_comm _ _
  have four_element_fin_vector : dist (a' ⊞₂ b) (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂ y.Y X)) =
      dist (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂ y.Y X)) (a' ⊞₂ b) := dist_comm _ _
  have h_ramsey_bound : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
  linarith [dist_triangle (i' ⊞₂ j) (a' ⊞₂ b) (i ⊞₂ j),
    dist_triangle (a' ⊞₂ b) (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂ y.Y X)) (i ⊞₂ j),
    dist_triangle (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂ y.Y X))
      (w.A.field_map P (ξ.Y A ⊞₂ y.Y X)) (i ⊞₂ j),
    dist_triangle (w.A.field_map P (ξ.Y A ⊞₂ y.Y X)) (a ⊞₂ b) (i ⊞₂ j)]

theorem equivalence_transfer_with_scalar_shift (hT : zmod_equidistribution_main.sieve_condition sc) {τ' : ℝ} (hτ : 0 < τ') (h_tendsto_5 : τ' ≤ sc.τ)
    (h_derivation_in : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_l_bound : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : approximation_data_field_sieve_construction w (∀ α, ZMod (Q α))} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le zmod_shift_add ξ (approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => approximation_data_field_sieve_construction.scaled_cycle θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_xi_in_r : matrix_word_data.shift_invariance_bounds ξ sc.G sc.G o) (hyR : matrix_word_data.shift_invariance_bounds y sc.G sc.G o)
    {core_prime_bound yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_in_subalgebra : ∀ P, Eqv (core_prime_bound P)) (h_y_witness : ∀ P, Eqv (yp P)) (hξ : approximation_condition_sieve_approximation sc τ' ξ core_prime_bound ε) (hy : approximation_condition_sieve_approximation sc τ' y yp ε) :
    sc.ω.weight_exception_sum_bound (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 1) fun P => approx_pair_shift_probabilistic_independence_bounds_2 (δ + 4 * ε + 4 * o + zmod_equidistribution_main.sieve_decay_power sc 1) (core_prime_bound P)
      (fun E => span_of_finset_pairwise Finset.univ (fun α => θ • kernel_quotient_path_construction (w.core P).W' fun o => E o α) ⊞₂ yp P E) :=
  linear_bound_transfer.main_transfer_theorem_linear_bound_transfer hT hτ h_tendsto_5 h_derivation_in hq hlq hQ h_l_bound θ hθ hle ho h_xi_in_r hyR h_in_subalgebra h_y_witness hξ hy

end spectral_character_approximation.normalization_structure
