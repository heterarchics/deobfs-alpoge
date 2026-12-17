module
public import Proofs.sieve_weighted_indicator
public import Proofs.equidistribution_error_bound
public import Proofs.crt_fiber_bijection
public import Proofs.pointwise_sum_distance
public import Proofs.zmod_mixed_repr_cardinality
public import Proofs.sieve_ratio_bounds
public import Proofs.convolution_isometry_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.linear_bound_transfer
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

private theorem error_term_def {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    116 * o + 124 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have cast_expansion_eq : (1000 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (1000 : ℝ) ^ 6 ≤ 10 ^ 18).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos valuation_subring_integral _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast valuation_subring_integral.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast valuation_subring_integral.le]; congr 1; norm_num
  have reduction_coordinate_height_dichotomy : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast valuation_subring_integral.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have a_le_bound : a ≤ 1 / 1000 := by
    by_contra hc
    push Not at hc
    have h1 : (1 / 1000 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have h_coeff_eq_5 : 1 / T ≤ (1 / 1000 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) cast_expansion_eq
    linarith
  rw [h2]
  rw [h3] at ho
  have e1 : 124 / T = 124 * a ^ 6 := by rw [← reduction_coordinate_height_dichotomy]; ring
  rw [e1]
  have hsq : 0 ≤ a ^ 2 := by positivity
  have ceiling_quotient_formula : a ^ 3 ≤ a ^ 2 * (1 / 1000) := by
    have := mul_le_mul_of_nonneg_left a_le_bound hsq; nlinarith
  have degree_formula_local_embedding_approximation : a ^ 6 ≤ a ^ 2 * (1 / 1000) := by
    have h4 : a ^ 4 ≤ 1 / 1000 := by
      have : a ^ 4 ≤ a := by
        have h1 : a ≤ 1 := by linarith
        calc a ^ 4 = a * a ^ 3 := by ring
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha0.le h1) ha0.le
          _ = a := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h4 hsq
    nlinarith
  nlinarith

theorem main_transfer_theorem_linear_bound_transfer (hT : zmod_equidistribution_main.sieve_condition sc) {τ' : ℝ} (hτ : 0 < τ') (h_tendsto_5 : τ' ≤ sc.τ)
    (h_derivation_in : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_l_bound : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : approximation_data_field_sieve_construction w (∀ α, ZMod (Q α))} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le zmod_shift_add ξ (approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => approximation_data_field_sieve_construction.scaled_cycle θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_xi_in_r : matrix_word_data.shift_invariance_bounds ξ sc.G sc.G o) (hyR : matrix_word_data.shift_invariance_bounds y sc.G sc.G o)
    {core_prime_bound yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_in_subalgebra : ∀ P, Eqv (core_prime_bound P)) (h_y_witness : ∀ P, Eqv (yp P)) (hξ : approximation_condition_sieve_approximation sc τ' ξ core_prime_bound ε) (hy : approximation_condition_sieve_approximation sc τ' y yp ε) :
    sc.ω.weight_exception_sum_bound (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 1) fun P => approx_pair_shift_probabilistic_independence_bounds_2 (δ + 4 * ε + 4 * o + zmod_equidistribution_main.sieve_decay_power sc 1) (core_prime_bound P)
      (fun E => span_of_finset_pairwise Finset.univ (fun α => θ • kernel_quotient_path_construction (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  classical
  have he : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z₀, zero_set_exists, -⟩ := exists_independent_rename (∀ α, ZMod (Q α)) (Z := fun _ : product_finite_type => (0 : ℕ)) ⟨∅, by intro x y _; rfl⟩
  have h_o_nonneg : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := h_xi_in_r Z₀ zero_set_exists
    exact dist_nonneg.trans hz
  have h_mem_6 := error_term_def hT.1 ho
  have analytic_approx : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hM := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω
    (equidistribution_error_bound.approximation_error_bound_equidistribution_error_bound h_in_subalgebra hξ) (equidistribution_error_bound.approximation_error_bound_equidistribution_error_bound h_y_witness hy))
    (path_x.main_approximation_distance_bound hT h_derivation_in hlq θ hθ ho h_xi_in_r hyR)
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω hM ?_ ?_
  · rw [he]
    have : (0 : ℝ) ≤ 124 / sc.T := by positivity
    have h2 : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
    linarith
  rintro P h_weighted_homog_sum ⟨⟨g1, g2⟩, rr⟩
  set m : ℕ := (P : ℕ) ^ sc.n with h_m_def
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P h_weighted_homog_sum).2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm : (m : ℝ) ≤ sc.Y ^ sc.n := by
    rw [h_m_def]; push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag _
  have h_ramification_tower : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.linear_log_cubic_bound]
  have hτ1 : τ' ≤ 1 := h_tendsto_5.trans (sc.tau_le_bound_2.trans (pow_le_one₀ (div_nonneg sc.chain_edge_lengths_positive.le (by linarith)) h_ramification_tower))
  have h_res_eq_zero : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_log_height_nonneg_2 : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_q_le_q_4 : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [h_log_height_nonneg_2 α])
  have integrality_iff_real_cast : ∀ α, (m : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (h_res_eq_zero α)]; nlinarith [hq α]
  have h_m_ne_zero_2 : ∀ α, (m : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (h_res_eq_zero α) (h_q_le_q_4 α)).trans (integrality_iff_real_cast α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [h_log_height_nonneg_2 α])]; nlinarith [hQ α]
  have m_le_all_q : ∀ α, m ≤ q α := fun α => by
    have h1 : (m : ℝ) ≤ q α := by
      have := integrality_iff_real_cast α
      rw [div_le_iff₀ (h_res_eq_zero α)] at this
      nlinarith [h_res_eq_zero α]
    exact_mod_cast h1
  have h_q_le_q_2 : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast h_q_le_q_4 α
  have : NeZero m := ⟨by rw [h_m_def]; exact pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨A, X, E_le_A, combined_approximation_property_number_theoretic_transfer, T, h_mul_le_16, hE, subalgebra_le_e, h_eval_ne_prob, h_intro_39, h_e_le_t, proper_analytic_data_9, h_finite_int_field, h_final_witness⟩ :=
    path_x.main_construction_existence_zmod_approximation_bounds (Q := Q) m m_le_all_q h_q_le_q_2
  have hA : uniform_random_variable A := indep_fst h_mul_le_16
  have hX : uniform_random_variable X := pair_independent_snd h_mul_le_16
  have hA' : uniform_random_variable fun o => zmod_shift_add (A o) (X o) := (zmod_crt_projection_bijections.decompose_and_bound_collisions 1 h_mul_le_16).1
  have hKP : ∃ a : algebraic_closure_zmod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  refine independent_family_pair_2.equivalence_distance_bound (h_in_subalgebra P) (path_x.equiv_sum_scaled_eqv θ (h_y_witness P)) hE ?_
  rw [path_x.distance_preservation_under_core_map hKP (w.core P) hE h_e_le_t proper_analytic_data_9 (h_in_subalgebra P) (h_y_witness P) θ]
  have d1 := g1 _ hA' _ (independent_family_pair_2.pairwise_indep_sum hE) fun α => (h_intro_39 α).trans (by linarith [h_m_ne_zero_2 α, integrality_iff_real_cast α, hwr α])
  have d2 := g1 A hA E_le_A (indep_fst hE) fun α => (subalgebra_le_e α).trans (by linarith [h_m_ne_zero_2 α, integrality_iff_real_cast α])
  have d3 := g2 X hX combined_approximation_property_number_theoretic_transfer (pair_independent_snd hE) fun α => (h_eval_ne_prob α).trans (by linarith [integrality_iff_real_cast α])
  have derivation_lift_to_poly := (path_x.approximation_error_bound_zmod_approximation_bounds (w.A.res P) hKP hX proper_analytic_data_9 h_finite_int_field h_final_witness m_le_all_q θ).trans
    (path_x.error_bound_at_most_one_over_T hT h_derivation_in hlq (fun α => (integrality_iff_real_cast α).trans (by linarith)) θ hθ)
  obtain ⟨r1, r2⟩ := rr A X h_mul_le_16
  have zero_character_bounded_denominator := hle.2 A X h_mul_le_16
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : dist (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂
      (approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => approximation_data_field_sieve_construction.scaled_cycle θ) y).Y X))
      (w.A.field_map P (ξ.Y A ⊞₂ (approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => approximation_data_field_sieve_construction.scaled_cycle θ) y).Y X)) ≤ δ :=
    (w.dist_nonexpanding_under P _ _).trans (by rw [dist_comm]; exact zero_character_bounded_denominator)
  set matrix_analyticity_and_symmetric_bounds := matrix_patch (w.A.res P) (fun α => shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α)) (fun _ => θ)
  set complex_matrix_analytic_diophantine_approximation := matrix_patch (w.A.res P) (fun α o => X o α) (fun _ => θ)
  set a' := w.A.field_map P (ξ.Y fun o => zmod_shift_add (A o) (X o))
  set a := w.A.field_map P (ξ.Y A)
  set b := w.A.field_map P (y.Y X)
  set i' := (w.core P).core_morphism_map (core_prime_bound P fun o => E_le_A o + combined_approximation_property_number_theoretic_transfer o)
  set i := (w.core P).core_morphism_map (core_prime_bound P E_le_A)
  set j := (w.core P).core_morphism_map (yp P combined_approximation_property_number_theoretic_transfer)
  have u1 := normed_smul_metric_space.op_lipschitz i' (matrix_analyticity_and_symmetric_bounds ⊞₂ j) a' (complex_matrix_analytic_diophantine_approximation ⊞₂ b)
  have primrec_snd_unpair := normed_smul_metric_space.op_lipschitz a (complex_matrix_analytic_diophantine_approximation ⊞₂ b) i (matrix_analyticity_and_symmetric_bounds ⊞₂ j)
  have witt_vector_generator_root_height_bounds_3_2 := normed_smul_metric_space.op_lipschitz matrix_analyticity_and_symmetric_bounds j complex_matrix_analytic_diophantine_approximation b
  have u4 := normed_smul_metric_space.op_lipschitz complex_matrix_analytic_diophantine_approximation b matrix_analyticity_and_symmetric_bounds j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have matrix_divisibility_implies_subspace_preservation : dist j b = dist b j := dist_comm _ _
  have linear_bound_coefficient : dist complex_matrix_analytic_diophantine_approximation matrix_analyticity_and_symmetric_bounds = dist matrix_analyticity_and_symmetric_bounds complex_matrix_analytic_diophantine_approximation := dist_comm _ _
  have aeval_homogeneous_scaling_span_integrality_transcendence : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith
  set R' := w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂
      (approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => approximation_data_field_sieve_construction.scaled_cycle θ) y).Y X) with hR'
  set R := w.A.field_map P (ξ.Y A ⊞₂ (approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => approximation_data_field_sieve_construction.scaled_cycle θ) y).Y X) with hR
  have s1 : dist (i' ⊞₂ (matrix_analyticity_and_symmetric_bounds ⊞₂ j)) (a' ⊞₂ (complex_matrix_analytic_diophantine_approximation ⊞₂ b)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm matrix_analyticity_and_symmetric_bounds complex_matrix_analytic_diophantine_approximation]
  have s2 : dist (a' ⊞₂ (complex_matrix_analytic_diophantine_approximation ⊞₂ b)) R' ≤ 60 * o + 61 / sc.T := by rw [dist_comm]; exact r2
  have main_theorem_chain_2_main_implication_chains : dist R R' ≤ δ := by rw [dist_comm]; exact bound_on_bind_one_pow_lie_lattice_entry_bounds
  have main_theorem_chain_3_main_implication_chains : dist R (a ⊞₂ (complex_matrix_analytic_diophantine_approximation ⊞₂ b)) ≤ 60 * o + 61 / sc.T := r1
  have hypotheses_implication_chain : dist (a ⊞₂ (complex_matrix_analytic_diophantine_approximation ⊞₂ b)) (i ⊞₂ (matrix_analyticity_and_symmetric_bounds ⊞₂ j)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm a i, dist_comm b j]
  rw [he]
  show dist (i' ⊞₂ (matrix_analyticity_and_symmetric_bounds ⊞₂ j)) (i ⊞₂ (matrix_analyticity_and_symmetric_bounds ⊞₂ j)) ≤ _
  have ceiling_quotient_formula := dist_triangle (i' ⊞₂ (matrix_analyticity_and_symmetric_bounds ⊞₂ j)) (a' ⊞₂ (complex_matrix_analytic_diophantine_approximation ⊞₂ b)) (i ⊞₂ (matrix_analyticity_and_symmetric_bounds ⊞₂ j))
  have degree_formula_local_embedding_approximation := dist_triangle (a' ⊞₂ (complex_matrix_analytic_diophantine_approximation ⊞₂ b)) R' (i ⊞₂ (matrix_analyticity_and_symmetric_bounds ⊞₂ j))
  have unit_shift_lemma := dist_triangle R' R (i ⊞₂ (matrix_analyticity_and_symmetric_bounds ⊞₂ j))
  have pair_four_eq_neg_2 := dist_triangle R (a ⊞₂ (complex_matrix_analytic_diophantine_approximation ⊞₂ b)) (i ⊞₂ (matrix_analyticity_and_symmetric_bounds ⊞₂ j))
  have pair_five_eq_inv : dist R' R ≤ δ := by rw [dist_comm]; exact main_theorem_chain_2_main_implication_chains
  have bounded_isotropic_set_cardinality : dist (i' ⊞₂ (matrix_analyticity_and_symmetric_bounds ⊞₂ j)) (i ⊞₂ (matrix_analyticity_and_symmetric_bounds ⊞₂ j)) ≤
      δ + 4 * ε + (120 * o + 124 / sc.T) := by
    have : (120 : ℝ) * o + 124 / sc.T = (60 * o + 61 / sc.T) + (60 * o + 61 / sc.T) + 2 / sc.T := by ring
    have h_one_in_sup : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  linarith

end spectral_character_approximation.normalization_structure.linear_bound_transfer
