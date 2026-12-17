module

public import Proofs.sieve_weighted_bounds
public import Proofs.large_param_existence_2
public import Proofs.diophantine_approx_bound_5
public import Proofs.equidistribution_approximation_bounds
public import Proofs.index_restriction_decomposition

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.diophantine_approximation_threshold.sub_3

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem field_existence_threshold_sub (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p ∈ R.special_primes_attached, ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
      ∑ k, (R.dense_embedding p.1).b (R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
          ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) - tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / 4 ≤
        (R.dense_embedding p.1).b (span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
          ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  obtain ⟨conditional_weight_function, hP⟩ := diophantine_approximation_bound_sub (L := L) β₀ A a K₀ Q cH
  obtain ⟨tower_height_base, hB⟩ := spectral_character_approximation.equidistribution_approximation_bounds.pointwise_lower_bound_on_sum (L := L) 1 2
  refine ⟨max (max cF 0) (max conditional_weight_function tower_height_base), ?_⟩
  intro threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨j_invariant_formula_sigma_embedding_derivations, hxF⟩ := hF threshold_n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_cubic_bound_9) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨fin_prefix, hxP⟩ := hP threshold_n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h_cubic_bound_9) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  have h_nonvanishing_5 : tower_height_base ≤ threshold_n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_cubic_bound_9
  refine ⟨max (max j_invariant_formula_sigma_embedding_derivations 3) (max fin_prefix 3), ?_⟩
  intro tendsto_to_zero_transverse_tendsto R hx p hp X full_theorem_hypotheses_bundle h_encard_le
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have h_exists_f : j_invariant_formula_sigma_embedding_derivations ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_valuation_lt_one_3 : fin_prefix ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx2 : (2 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx0 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  obtain ⟨h_intro_23, h_intro_var_14, -, -, h_sieve_bound_4, -, -, -, -, -, hcard, -⟩ := hxF tendsto_to_zero_transverse_tendsto R h_exists_f
  have existence_special_eigenvector := hxP tendsto_to_zero_transverse_tendsto R h_valuation_lt_one_3 p hp X full_theorem_hypotheses_bundle h_encard_le
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (h_intro_23 p (R.index_to_component k)).nonneg ⟨k, rfl⟩ τ u
  have h_s_le_bound : ∀ k τ u, R.S k τ u ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 := by
    intro k τ u
    have h := h_intro_var_14 p (R.index_to_component k) τ u
    have h0 : ∑ k' ∈ Finset.univ.filter (fun k' => R.index_to_component k' = R.index_to_component k),
          R.S k' ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) ≤
        ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k' ∈ Finset.univ.filter (fun k' => R.index_to_component k' = R.index_to_component k),
          R.S k' ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log (R.L' p).P) :=
      Finset.single_le_sum (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.index_to_component k' = R.index_to_component k),
          R.S k' ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + (i : ℝ) * Real.log (R.L' p).P))
        (fun i _ => Finset.sum_nonneg fun k' _ => hS0 _ _ _) (Finset.mem_range.2 (Nat.succ_pos _))
    have h1 : R.S k τ u ≤ ∑ k' ∈ Finset.univ.filter (fun k' => R.index_to_component k' = R.index_to_component k),
          R.S k' ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) := by
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      exact Finset.single_le_sum (f := fun k' => R.S k' τ u) (fun k' _ => hS0 _ _ _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    linarith
  have homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ k τ j, (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) τ j ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by
    intro k τ j
    show ⌊sInf ((fun μ => R.S k τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ))) '' (R.L' p).union_of_sets_for_block j)⌋₊ ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling
    have hs : sInf ((fun μ => R.S k τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ))) '' (R.L' p).union_of_sets_for_block j) ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) := by
      rcases Set.eq_empty_or_nonempty ((fun μ => R.S k τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ))) '' (R.L' p).union_of_sets_for_block j)
        with he | ⟨y, hy⟩
      · rw [he, Real.sInf_empty]
        exact Nat.cast_nonneg _
      · have hb : BddBelow ((fun μ => R.S k τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ))) '' (R.L' p).union_of_sets_for_block j) :=
          ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact hS0 _ _ _⟩
        refine (csInf_le hb hy).trans ?_
        obtain ⟨μ, -, rfl⟩ := hy
        have h1 := h_s_le_bound k τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ))
        have h2 : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := Nat.cast_nonneg _
        linarith
    exact (Nat.floor_mono hs).trans (Nat.floor_natCast _).le
  have z_lower_bound_2 : (100 : ℝ) ≤ R.Z := R.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < R.Z := by linarith
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := lt_of_lt_of_le (pow_pos h_z_nonneg _) R.sieve_height_bound
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have q0_cube_pos : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have ha0 : tendsto_to_zero_transverse_tendsto.a₀ = tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := rfl
  have hβ : R.β = tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 3 := by rw [R.β_eq, ha0]
  have h_a0_pos_3 : 0 < tendsto_to_zero_transverse_tendsto.a₀ := by rw [ha0]; exact mul_pos hh hx0
  have beta_ne_zero : 0 ≤ R.β := by rw [hβ]; positivity
  have mod_range_le : R.β ≤ tendsto_to_zero_transverse_tendsto.a₀ := by rw [hβ]; exact div_le_self h_a0_pos_3.le (one_le_pow₀ integral_valued_implies_bounded_denominator)
  have deriv_adjoin : (R.L' p).g.β = R.β := R.beta_preserved p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold main_structure_spectral_character_approximation.A
    rw [deriv_adjoin]
    show ((R.β * R.Z).toNNReal : ℝ) = R.β * R.Z
    rw [Real.coe_toNNReal _ (mul_nonneg beta_ne_zero h_z_nonneg.le)]
  have h_case : 1 ≤ scalar_multiple_of_set_sequence := by
    have hT : (100 : ℝ) ≤ R.Z ^ scalar_multiple_of_set_sequence := R.t_eq_z_pow ▸ R.sc'.sc_T_lower_bound
    have hgen : ∀ n : ℕ, (100 : ℝ) ≤ R.Z ^ n → 1 ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        norm_num at hn
      · exact h
    exact hgen scalar_multiple_of_set_sequence hT
  have card_sum_bound_3 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨1⟩
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by omega)
  have hI1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
  have h_sym_in_implies : Real.sqrt tendsto_to_zero_transverse_tendsto.I ≤ tendsto_to_zero_transverse_tendsto.I := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I by linarith), Real.sqrt_nonneg (tendsto_to_zero_transverse_tendsto.I : ℝ)]
  have hxa : (tendsto_to_zero_transverse_tendsto.I : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ 4 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
    have h1 : (tendsto_to_zero_transverse_tendsto.I : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ 4 ≤ tendsto_to_zero_transverse_tendsto.x ^ a * tendsto_to_zero_transverse_tendsto.x ^ 4 :=
      mul_le_mul_of_nonneg_right tendsto_to_zero_transverse_tendsto.principal_ideal_in_integral_closure (by positivity)
    have h2 : tendsto_to_zero_transverse_tendsto.x ^ a * tendsto_to_zero_transverse_tendsto.x ^ 4 = tendsto_to_zero_transverse_tendsto.x ^ (a + 4) := by
      rw [Real.rpow_add hx0, ← Real.rpow_natCast]
      norm_num
    have h3 : tendsto_to_zero_transverse_tendsto.x ^ (a + 4) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.a_nonneg])
    linarith
  have v_le_bound_expr : Real.sqrt tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc Real.sqrt tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 * (R.q₀ : ℝ) ^ 3 := by gcongr
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        mul_le_mul hxa hq3 (by positivity) (by positivity)
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.z_upper_bound
  have h_power_le_r : tendsto_to_zero_transverse_tendsto.x ^ 120 ≤ R.Z := by
    have hypothesis_15 : tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ integral_valued_implies_bounded_denominator)) R.z_upper_bound
    have power_bound_14 : tendsto_to_zero_transverse_tendsto.x ^ ((120 : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.a_nonneg])
    rw [Real.rpow_natCast] at power_bound_14
    linarith
  have integrality_iff_real_cast : tendsto_to_zero_transverse_tendsto.log_sq_ceiling = ⌈tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2⌉₊ := rfl
  have h_log_nonneg_59 : 0 < Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_pos (by linarith)
  have h_height_bound_23 : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h_witness_27 : 1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by
    rw [integrality_iff_real_cast]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have witt_map_eq : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ (R.L' p).Z := by
    show (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ R.Z
    rw [integrality_iff_real_cast]
    have hy0 : 0 ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := by positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 3 := by
      have : Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 := pow_le_pow_left₀ h_log_nonneg_59.le h_height_bound_23 2
      nlinarith
    have h_pow_lower_bound_7 : (2 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 117 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 117)
    have h_one_le_cube_2 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 3 := one_le_pow₀ hx1
    have h120 : tendsto_to_zero_transverse_tendsto.x ^ 3 + 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ 120 := by
      rw [show tendsto_to_zero_transverse_tendsto.x ^ 120 = tendsto_to_zero_transverse_tendsto.x ^ 3 * tendsto_to_zero_transverse_tendsto.x ^ 117 by ring]
      nlinarith
    linarith
  have h_good_regime : ∀ k, (R.L' p).parameter_size_constraints_complexity_degree_bounds tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q := by
    intro k
    refine ⟨h_witness_27, ?_, witt_map_eq, spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds (R.L' p) (homogeneous_lift_valuation_coefficient_matrix_encoding k), h_sieve_bound_4⟩
    have h := witt_map_eq.trans R.z_le_sc_n
    exact_mod_cast h
  have hU : uniform_random_variable (fun o => ((fun k => X k o), fun b => full_theorem_hypotheses_bundle b o)) := h_encard_le
  have h_j_comp_u : (R.L' p).family_independence (q := fun _ : R.irreducible_complex_representation_data => tendsto_to_zero_transverse_tendsto.q) X :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst (E := fun o k => X k o) (E' := fun o b => full_theorem_hypotheses_bundle b o) hU
  have hdist : dist ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) filtration_data_field_galois_approximation.o ≤ ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [hA]
    show _ ≤ R.β * R.Z * R.sc'.T
    rw [R.t_eq_z_pow]
    have e1 : tendsto_to_zero_transverse_tendsto.a₀ * Real.sqrt tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 =
        R.β * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 * (R.q₀ : ℝ) ^ 3) := by
      rw [hβ, div_mul_eq_mul_div, eq_div_iff q0_cube_pos.ne']
      ring
    calc dist ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) filtration_data_field_galois_approximation.o ≤ tendsto_to_zero_transverse_tendsto.a₀ * Real.sqrt tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 := existence_special_eigenvector.2
      _ = R.β * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 * (R.q₀ : ℝ) ^ 3) := e1
      _ ≤ R.β * R.Z := mul_le_mul_of_nonneg_left v_le_bound_expr beta_ne_zero
      _ ≤ R.β * R.Z * R.Z ^ scalar_multiple_of_set_sequence := le_mul_of_one_le_right (mul_nonneg beta_ne_zero h_z_nonneg.le) (one_le_pow₀ (by linarith))
  have h_sum_bound_3 : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / 4 := by
    rw [hA]
    show R.β * R.Z * (R.Z ^ 2)⁻¹ ≤ _
    have e2 : R.β * R.Z * (R.Z ^ 2)⁻¹ = R.β / R.Z := by
      field_simp <;> ring
    rw [e2, Real.rpow_neg hx0.le, show ((8 : ℝ)) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_pow_lower_3 : (4 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 112 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 112)
    have z_sub_x_ne_zero : 4 * tendsto_to_zero_transverse_tendsto.x ^ 8 ≤ tendsto_to_zero_transverse_tendsto.x ^ 120 := by
      rw [show tendsto_to_zero_transverse_tendsto.x ^ 120 = tendsto_to_zero_transverse_tendsto.x ^ 8 * tendsto_to_zero_transverse_tendsto.x ^ 112 by ring]
      nlinarith [pow_pos hx0 8]
    have h4 : 4 * tendsto_to_zero_transverse_tendsto.x ^ 8 ≤ tendsto_to_zero_transverse_tendsto.I * R.Z := z_sub_x_ne_zero.trans (h_power_le_r.trans (le_mul_of_one_le_left h_z_nonneg.le hI1))
    have h_x_le_pow8 : tendsto_to_zero_transverse_tendsto.x ^ 8 ≠ 0 := (pow_pos hx0 8).ne'
    have hy0 : 0 ≤ (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹ := inv_nonneg.2 (pow_pos hx0 8).le
    have h_eval_pair : tendsto_to_zero_transverse_tendsto.a₀ * (tendsto_to_zero_transverse_tendsto.x ^ 8 * (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹) = tendsto_to_zero_transverse_tendsto.a₀ := by rw [mul_inv_cancel₀ h_x_le_pow8, mul_one]
    have hint := mul_le_mul_of_nonneg_left h4 (show 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ * (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹ / 4 by positivity)
    have hbz : R.β / R.Z ≤ tendsto_to_zero_transverse_tendsto.a₀ / R.Z := div_le_div_of_nonneg_right mod_range_le h_z_nonneg.le
    refine hbz.trans ?_
    rw [div_le_iff₀ h_z_nonneg]
    linarith [hint, h_eval_pair]
  have intro_hypothesis : (R.L' p).valid_encoding_structure_conditional_midpoint_protocol tower_height_base := (R.valid_encoding_conditional p.1 p.2).mono h_nonvanishing_5
  have h_card_eq_degree : (Fintype.card R.irreducible_complex_representation_data : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have key := hB (R.L' p) intro_hypothesis (ν := R.irreducible_complex_representation_data) tendsto_to_zero_transverse_tendsto.log_sq_ceiling (fun k => (R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k)))
    (fun _ => tendsto_to_zero_transverse_tendsto.q) X h_card_eq_degree h_good_regime h_j_comp_u ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) existence_special_eigenvector.1 hdist
  have F_a_relation : ∑ k, (R.dense_embedding p.1).b (R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
          ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.dense_embedding p.1).b (span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
          ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) := key
  linarith

end spectral_character_approximation.diophantine_approximation_threshold.sub_3
