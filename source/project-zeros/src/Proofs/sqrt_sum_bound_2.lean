module

public import Proofs.sieve_weighted_bounds
public import Proofs.entropy_bound_number_field
public import Proofs.prime_weight_entropy_bounds
public import Proofs.asymptotic_polynomial_bound
public import Proofs.diophantine_approximation_sieve_2
public import Proofs.ring_hom_split_primes
public import Proofs.galois_approximation_norm

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.prime_weight_entropy_bounds

theorem le_of_sq_le_sq_nonneg {u v : ℝ} (boolean_component_weight : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < u + v)]

theorem sqrt_bound_product {t I x S : ℝ} (hI : 0 ≤ I) (hx : 0 ≤ x) (h : t ≤ I * (x ^ 2 * S)) :
    Real.sqrt t ≤ Real.sqrt I * (x * Real.sqrt S) := by
  have e : Real.sqrt I * (x * Real.sqrt S) = Real.sqrt (I * (x ^ 2 * S)) := by
    rw [Real.sqrt_mul hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  rw [e]
  exact Real.sqrt_le_sqrt h

end spectral_character_approximation.prime_weight_entropy_bounds

namespace spectral_character_approximation

open MeasureTheory
open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem full_sieve_construction.main_sum_bound_spectral_character_approximation :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ v : R.supp → Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L, (∀ p b, (R.L' p).good_vector_condition_spectral_character_approximation tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) (v p b)) →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) +
          ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) ≤
        tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ 5 * Real.sqrt tendsto_to_zero_transverse_tendsto.I := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c2, norm_inv_two_complex_le_one⟩ := sieve_support_properties.filter_at_infinity (L := L) β₀ A a K₀ Q cH
  refine ⟨max 4 c2, fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  have h_c_sq_bound : 4 ≤ threshold_n := le_trans (le_max_left _ _) h_cubic_bound_9
  obtain ⟨c0_prime_bound, hx2⟩ := norm_inv_two_complex_le_one threshold_n (le_trans (le_max_right _ _) h_cubic_bound_9) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have moller_column_decomposition : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have moller_character_formula : (0 : ℝ) ≤ d := by linarith
  obtain ⟨schwarz_lemma_monotonicity, h_e_eq_zero⟩ : ∃ schwarz_lemma_monotonicity : ℝ, schwarz_lemma_monotonicity = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨edge_valuation_dichotomy, h_z_nonneg⟩ : ∃ edge_valuation_dichotomy : ℝ,
      edge_valuation_dichotomy = 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := ⟨_, rfl⟩
  obtain ⟨n0_times_c0_cubed_bound, -, hx3⟩ := prime_weight_entropy_bounds.energy_difference_inequality d (max 1 schwarz_lemma_monotonicity) (max 1 edge_valuation_dichotomy) (Real.log K₀) moller_column_decomposition
    (le_max_left _ _) (le_max_left _ _) (Real.log_natCast_nonneg K₀)
  refine ⟨max (max c0_prime_bound n0_times_c0_cubed_bound) 16, fun tendsto_to_zero_transverse_tendsto R hx v boolean_component_weight X full_theorem_hypotheses_bundle h_encard_le => ?_⟩
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have c0prime_lower_bound : c0_prime_bound ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have cubed_le_x : n0_times_c0_cubed_bound ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_lower_bound_43 : (16 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, h_witt_cong, -⟩ := hx2 tendsto_to_zero_transverse_tendsto R c0prime_lower_bound
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx0 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
  have lx_nonneg : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_nonneg hx1
  have h_log_pos_2 : 0 < Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_pos (by linarith)
  have rank_subset_le : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hcc : 1 ≤ c := le_trans R.c_h_lower_bound R.ch_le_c
  have hT : (100 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T := tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound
  have h_continuous_3 : tendsto_to_zero_transverse_tendsto.sc.T ≤ tendsto_to_zero_transverse_tendsto.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have sc_t_le_h : tendsto_to_zero_transverse_tendsto.sc.T ≤ tendsto_to_zero_transverse_tendsto.h := le_trans h_continuous_3 tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := by linarith
  have h_mem_t : tendsto_to_zero_transverse_tendsto.h ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_closure_le : tendsto_to_zero_transverse_tendsto.h ≤ tendsto_to_zero_transverse_tendsto.sc.lo :=
    le_trans h_mem_t (le_trans (le_self_pow₀ (by nlinarith) (by omega)) tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.lower_endpoint_bound)
  have h_lo_le_one : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.lo := by linarith
  have ha0 : 0 < tendsto_to_zero_transverse_tendsto.a₀ := by show 0 < tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x; exact mul_pos hh hx0
  have h_log_bound_53 : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 + 1 := by
    unfold sieve_data_spectral_character_approximation.log_sq_ceiling; exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have h_map_poly_ge_one : 1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by unfold sieve_data_spectral_character_approximation.log_sq_ceiling; exact Nat.ceil_pos.mpr (mul_pos hx0 (pow_pos h_log_pos_2 2))
  have one_le_map_poly : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by exact_mod_cast h_map_poly_ge_one
  have h_q0_norm_pos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.q0_prime.pos
  have h_int_rat_pair : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have fourier_parity : 1 ≤ schwarz_lemma_monotonicity := by
    have ha := R.a_nonneg
    have h_card_mul_le : (1 : ℝ) ≤ cH := by exact_mod_cast R.c_h_lower_bound
    rw [h_e_eq_zero]; nlinarith
  have hxq : tendsto_to_zero_transverse_tendsto.x ≤ (R.q₀ : ℝ) :=
    calc tendsto_to_zero_transverse_tendsto.x = tendsto_to_zero_transverse_tendsto.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ schwarz_lemma_monotonicity := Real.rpow_le_rpow_of_exponent_le hx1 fourier_parity
      _ ≤ R.q₀ := by rw [h_e_eq_zero]; exact R.analytic_closure_bound
  have h_log_ge_two_2 : 2 ≤ Real.log R.q₀ := by
    rw [Real.le_log_iff_exp_le h_q0_norm_pos]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h_log_pos_6 : 0 ≤ Real.log R.q₀ := by linarith
  have h_log_bound_94 : Real.log R.q₀ ≤ Real.log 2 + max 1 schwarz_lemma_monotonicity * Real.log tendsto_to_zero_transverse_tendsto.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * tendsto_to_zero_transverse_tendsto.x ^ schwarz_lemma_monotonicity) :=
      Real.log_le_log h_q0_norm_pos (by rw [h_e_eq_zero]; exact R.q_le_two_x)
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have := mul_le_mul_of_nonneg_right (le_max_right 1 schwarz_lemma_monotonicity) lx_nonneg
    linarith
  have z_lower_bound_2 : (100 : ℝ) ≤ R.Z := R.lower_bound_z
  have h_log_nonneg_39 : 0 ≤ Real.log R.Z := Real.log_nonneg (by linarith)
  have log_radius_bound : Real.log R.Z ≤ max 1 edge_valuation_dichotomy * Real.log tendsto_to_zero_transverse_tendsto.x := by
    have h1 := Real.log_le_log (by linarith) R.Z_O_i_le_S
    rw [Real.log_rpow hx0] at h1
    have h2 : (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * Real.log tendsto_to_zero_transverse_tendsto.x ≤
        max 1 edge_valuation_dichotomy * Real.log tendsto_to_zero_transverse_tendsto.x :=
      mul_le_mul_of_nonneg_right (by rw [← h_z_nonneg]; exact le_max_right 1 edge_valuation_dichotomy) lx_nonneg
    push_cast at h1 h2 ⊢
    linarith
  have h_log_bound_6 : tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ R.Z := by
    have h3 : tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 3 := by
      have : Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 := pow_le_pow_left₀ lx_nonneg rank_subset_le 2
      calc tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ 2 := mul_le_mul_of_nonneg_left this hx0.le
        _ = tendsto_to_zero_transverse_tendsto.x ^ 3 := by ring
    have h4 : tendsto_to_zero_transverse_tendsto.x ^ (3 : ℕ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have := R.a_nonneg
      push_cast
      linarith
    have h5 : tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hx0 _).le (one_le_pow₀ h_int_rat_pair)) R.z_upper_bound
    linarith
  have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast R.prime_q.pos
  have h_membership_2 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have h_log_le_log_4 : Real.log (Q : ℝ) ≤ Real.log K₀ := Real.log_le_log q_pos_3 (by exact_mod_cast R.q_le_k0)
  have commutator_in_r := hx3 tendsto_to_zero_transverse_tendsto.x cubed_le_x (Real.log R.q₀) (Real.log R.Z) tendsto_to_zero_transverse_tendsto.log_sq_ceiling (Real.log Q) h_log_pos_6 h_log_bound_94 h_log_nonneg_39 log_radius_bound
    (Nat.cast_nonneg _) h_log_bound_53 h_membership_2 h_log_le_log_4
  have q_prime_eq : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n := by simp [full_sieve_construction.q']
  have h_q_prime_pos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have h_one_le_lo_cubed : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := one_le_pow₀ h_lo_le_one
  have approximation_bound_4 : (R.q' : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 ≤ tendsto_to_zero_transverse_tendsto.q := by rw [q_prime_eq]; exact R.q_bound
  have q_norm_bound_2 : (R.q' : ℝ) ≤ tendsto_to_zero_transverse_tendsto.q := by nlinarith
  have h_log_q_le_q : Real.log R.q' ≤ Real.log tendsto_to_zero_transverse_tendsto.q := Real.log_le_log h_q_prime_pos q_norm_bound_2
  have h_log_inverse_eq : Real.log tendsto_to_zero_transverse_tendsto.q ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 := tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds
  have hN : (tendsto_to_zero_transverse_tendsto.N : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin tendsto_to_zero_transverse_tendsto.N)))
      (t := (Finset.univ : Finset (Fin tendsto_to_zero_transverse_tendsto.I))) (f := tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure) (by intro x _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h' : (tendsto_to_zero_transverse_tendsto.N : ℝ) = ∑ b : Fin tendsto_to_zero_transverse_tendsto.I,
        (((Finset.univ.filter fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b).card : ℕ) : ℝ) := by exact_mod_cast h
    rw [h']
    calc ∑ b : Fin tendsto_to_zero_transverse_tendsto.I, (((Finset.univ.filter fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b).card : ℕ) : ℝ)
        ≤ ∑ _b : Fin tendsto_to_zero_transverse_tendsto.I, tendsto_to_zero_transverse_tendsto.x := Finset.sum_le_sum fun b _ => tendsto_to_zero_transverse_tendsto.fiber_card_bound_2 b
      _ = tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpc : (R.chain_module_at_index : ℝ) ≤ 3 * Real.log R.q₀ := by
    unfold full_sieve_construction.chain_module_at_index full_sieve_construction.log_q_zero full_sieve_construction.rescaled_eta
    have hη : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
    have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.h_m0_pos
    exact grid_count_bound (div_pos hη (by linarith))
      (le_trans (div_le_self hη.le hM) (le_trans tendsto_to_zero_transverse_tendsto.eta_bound_7 (by norm_num))) h_log_ge_two_2
  have hI0 : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := Nat.cast_nonneg _
  have card_bound_10 : (Fintype.card R.irreducible_complex_representation_data : ℝ) + tendsto_to_zero_transverse_tendsto.I ≤ tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x + 3 * Real.log R.q₀ + 1) := by
    have : Fintype.card R.irreducible_complex_representation_data = tendsto_to_zero_transverse_tendsto.N + tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index := by
      simp [full_sieve_construction.irreducible_complex_representation_data, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [this]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hpc hI0
    linarith
  have h_finrank_pos : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) = d := by rw [hd, independent_set_frobenius_density.discriminator_card_equals_galois tendsto_to_zero_transverse_tendsto.w.tomasking_structure]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * d * (tendsto_to_zero_transverse_tendsto.x + 3 * Real.log R.q₀ + 1) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; have := mul_nonneg moller_character_formula (by linarith : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x + 3 * Real.log R.q₀ + 1); linarith
  have h_det_norm_lower_bound : ((Fintype.card R.irreducible_complex_representation_data : ℝ) + tendsto_to_zero_transverse_tendsto.I) * (d * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2)) ≤ tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x ^ 2 * S) := by
    have := mul_le_mul_of_nonneg_right card_bound_10 (mul_nonneg moller_character_formula (by positivity : (0 : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2))
    rw [hS]; linarith
  have hP0 : (0 : ℝ) ≤ Fintype.card R.irreducible_complex_representation_data := Nat.cast_nonneg _
  have hUp : uniform_random_variable fun o => ((fun k => X k o), fun b => full_theorem_hypotheses_bundle b o) := h_encard_le
  have b_in_k0 : uniform_random_variable (fun o b => full_theorem_hypotheses_bundle b o) := pair_independent_snd (E := fun o k => X k o) hUp
  have h_proper_analytic : ∀ b, uniform_random_variable (full_theorem_hypotheses_bundle b) := fun b => ((indep_pi_iff (E := fun b o => full_theorem_hypotheses_bundle b o)).1 b_in_k0).1 b
  let e : (R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) × (Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') ≃
      (R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) × (Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) tendsto_to_zero_transverse_tendsto.q (-lift_vec_to_O (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (z.2 (R.index_to_component k))), z.2)
      invFun := fun z => (fun k => z.1 k - basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) tendsto_to_zero_transverse_tendsto.q (-lift_vec_to_O (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (z.2 (R.index_to_component k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have h_analytic_at_5 : uniform_random_variable (shifted_pair (fun o k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o) (fun o b => full_theorem_hypotheses_bundle b o)) := indep_equiv_map hUp e
  have h_val_bound_6 : uniform_random_variable (fun o k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o) := indep_fst h_analytic_at_5
  have h_norm_sq_eq : norm_from_origin (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ^ 2 = R.complexity_bound_independence_sieve_construction := by
    unfold full_sieve_construction.wrapped_auxiliary_combination
    rw [norm_sq_W_eq_H h_val_bound_6.1, entropy_eq_log_card_uniform h_val_bound_6]
    unfold full_sieve_construction.complexity_bound_independence_sieve_construction
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have h_analytic_closure_5 : R.complexity_bound_independence_sieve_construction ≤ tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x ^ 2 * S) := by
    unfold full_sieve_construction.complexity_bound_independence_sieve_construction
    rw [h_finrank_pos]
    have h1 := mul_le_mul_of_nonneg_left h_log_inverse_eq (mul_nonneg hP0 moller_character_formula)
    have h0 := mul_nonneg hI0 (mul_nonneg moller_character_formula (by positivity : (0 : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2))
    linarith
  have h_analytic_4 : norm_from_origin (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ≤ Real.sqrt tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle))]
    exact prime_weight_entropy_bounds.sqrt_bound_product hI0 hx0.le (by rw [h_norm_sq_eq]; exact h_analytic_closure_5)
  have h_sum_elim_eq : measurable_wrt (fun o => ((fun b => basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (Q ^ R.r') (tendsto_to_zero_transverse_tendsto.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o)),
      fun k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o)) (fun o => ((fun k => X k o), fun b => full_theorem_hypotheses_bundle b o)) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have h_witness_59 : ∀ b, full_theorem_hypotheses_bundle b ω = full_theorem_hypotheses_bundle b ω' := fun b => congrFun h2 b
    simp only [full_sieve_construction.auxiliary_linear_combination_independence_sieve_construction, additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.elementary_row_map, additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, hX, h_witness_59]
  have hL2 : Loc (fun o => ((fun b => basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (Q ^ R.r') (tendsto_to_zero_transverse_tendsto.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o)),
      fun k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o)) := by
    obtain ⟨I, hI⟩ := hUp.1
    exact ⟨I, fun ω ω' hω => h_sum_elim_eq ω ω' (hI hω)⟩
  have hcard : Real.log (Fintype.card ((R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) × (Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'))) =
      Fintype.card R.irreducible_complex_representation_data * (Fintype.card tendsto_to_zero_transverse_tendsto.w.D * Real.log tendsto_to_zero_transverse_tendsto.q) +
        tendsto_to_zero_transverse_tendsto.I * (Fintype.card tendsto_to_zero_transverse_tendsto.w.D * Real.log R.q') := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
    try ring
  have norm_sq_bound_3 : norm_from_origin (R.zmod_two X full_theorem_hypotheses_bundle) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x ^ 2 * S) := by
    unfold full_sieve_construction.zmod_two
    rw [norm_sq_W_eq_H hL2]
    refine le_trans (entropy_deterministic_map hUp.1 h_sum_elim_eq) ?_
    rw [entropy_eq_log_card_uniform hUp, hcard, h_finrank_pos]
    have e1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_log_inverse_eq moller_character_formula) hP0
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_log_q_le_q.trans h_log_inverse_eq) moller_character_formula) hI0
    linarith only [e1, e2, h_det_norm_lower_bound]
  have zmod_two_2 : norm_from_origin (R.zmod_two X full_theorem_hypotheses_bundle) ≤ Real.sqrt tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 (R.zmod_two X full_theorem_hypotheses_bundle))]
    exact prime_weight_entropy_bounds.sqrt_bound_product hI0 hx0.le norm_sq_bound_3
  have hwt : ∀ p : place_type_measure_minkowski_constructions L, 0 ≤ tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p := fun p => by
    simp only [Ext.normalized_log_norm_field_ext_galois_submodule]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_subset_span : ∀ p ∈ R.min_as_double_indicator_sum, (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    intro p hp
    have hK : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact h.2
    · have := R.q_le_k0; omega
  have hmn : tendsto_to_zero_transverse_tendsto.log_sq_ceiling ≤ R.sc'.n := by rw [R.n'_eq]; unfold sieve_data_spectral_character_approximation.log_sq_ceiling; exact Nat.ceil_mono h_log_bound_6
  obtain ⟨modular_function_space, h_has_fderiv_2⟩ : ∃ modular_function_space : ℝ, modular_function_space = Real.sqrt (d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.Z + 1) := ⟨_, rfl⟩
  have h_analytic_closure : 0 ≤ d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.Z + 1 := by
    exact add_nonneg (mul_nonneg (mul_nonneg moller_character_formula (Nat.cast_nonneg tendsto_to_zero_transverse_tendsto.log_sq_ceiling)) h_log_nonneg_39) zero_le_one
  have existence_special_eigenvector : ∀ p ∈ R.min_as_double_indicator_sum, norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) ≤
      tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * (modular_function_space + tendsto_to_zero_transverse_tendsto.x * Real.sqrt S)) := by
    intro p hp
    have lam_pow_bound : (5 : ℝ) ≤ (p.1.1.P : ℕ) := by exact_mod_cast (R.pl p.1 p.2).lower_bound_on_M
    have hP0 : (0 : ℝ) < (p.1.1.P : ℕ) := by linarith only [lam_pow_bound]
    have h_frac_simplify : 0 < tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 := by
      unfold sieve_data_spectral_character_approximation.prime_scaled_bound; exact div_pos (mul_pos (by linarith only [one_le_map_poly]) ha0) hP0
    have intro_hypothesis := R.valid_encoding_conditional p.1 p.2
    have hZT : R.Z ≤ R.sc'.T :=
      le_trans (le_self_pow₀ (by linarith only [z_lower_bound_2] : (1 : ℝ) ≤ R.Z) (by omega : threshold_n ≠ 0)) intro_hypothesis.2.1
    have h_graded_ring_cond : (R.L' p).g.β ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 := by
      show (R.pl p.1 p.2).g.β ≤ _
      rw [R.beta_preserved, R.β_eq]
      unfold sieve_data_spectral_character_approximation.prime_scaled_bound sieve_data_spectral_character_approximation.a₀
      have h_pow_bound_8 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
        have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h_subset_span p hp
        exact le_trans this (pow_le_pow_right₀ h_int_rat_pair (by norm_num))
      have hhx : 0 < tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := mul_pos hh hx0
      calc tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x / (R.q₀ : ℝ) ^ 3 ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hhx.le hP0 h_pow_bound_8
        _ ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * (tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x) / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_left hhx.le one_le_map_poly) hP0.le
    have hypotheses_imply_all_satisfying : ∀ b, chain_and_tails_property tendsto_to_zero_transverse_tendsto.w R.sc' R.nat_matrix_to_real R.B' tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).weighted_step_function (v p b)) := fun b => by
      obtain ⟨-, -, -, hon, -⟩ := boolean_component_weight p b
      exact ⟨h_map_poly_ge_one, hmn, (R.L' p).g, (R.L' p).beta_T_bounds, (R.L' p).beta_times_t_le_b_2, hon⟩
    have hb : ∀ b, norm_from_origin ((R.L' p).A • R.ℛ.sieve_map_definition ((R.L' p).weighted_step_function (v p b)) R.q' (full_theorem_hypotheses_bundle b)) ^ 2 ≤
        tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 ^ 2 * (d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.Z + 1) := by
      intro b
      obtain ⟨-, -, hAv, hon, -⟩ := boolean_component_weight p b
      have := prime_weight_entropy_bounds.entropy_bound_number_field (R.L' p) R.nat_matrix_to_real_2 hZT h_frac_simplify hon h_map_poly_ge_one hmn hAv h_graded_ring_cond h_witt_cong (h_proper_analytic b)
      rw [hd]; exact this
    have hy : ∀ b, is_nonpositive_on_special_set ((R.L' p).A • R.ℛ.sieve_map_definition ((R.L' p).weighted_step_function (v p b)) R.q' (full_theorem_hypotheses_bundle b)) := fun b =>
      (R.ℛ.apply_satisfies (full_theorem_hypotheses_bundle b) (hypotheses_imply_all_satisfying b) h_witt_cong (h_proper_analytic b)).smul _
    have hf : ∀ b, stabilizer_of_coloring (full_theorem_hypotheses_bundle b) ((R.L' p).A • R.ℛ.sieve_map_definition ((R.L' p).weighted_step_function (v p b)) R.q' (full_theorem_hypotheses_bundle b)) := fun b =>
      prime_weight_entropy_bounds.scalar_mul_preserves_vanishing tendsto_to_zero_transverse_tendsto.w (R.ℛ.fix (full_theorem_hypotheses_bundle b) (hypotheses_imply_all_satisfying b) h_witt_cong (h_proper_analytic b)) _
    have height_product_bound_height_invariance_and_dependence := prime_weight_entropy_bounds.entropy_sum_decomposition tendsto_to_zero_transverse_tendsto.w (X := full_theorem_hypotheses_bundle) b_in_k0
      (fun b => (R.L' p).A • R.ℛ.sieve_map_definition ((R.L' p).weighted_step_function (v p b)) R.q' (full_theorem_hypotheses_bundle b)) hy hf
    have h_norm_bound_17 : norm_from_origin (span_of_finset_pairwise Finset.univ fun b => (R.L' p).A • R.ℛ.sieve_map_definition ((R.L' p).weighted_step_function (v p b)) R.q' (full_theorem_hypotheses_bundle b)) ≤
        tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * modular_function_space) := by
      apply prime_weight_entropy_bounds.le_of_sq_le_sq_nonneg
        (mul_nonneg h_frac_simplify.le (mul_nonneg (Real.sqrt_nonneg _) (by rw [h_has_fderiv_2]; exact Real.sqrt_nonneg _)))
      rw [height_product_bound_height_invariance_and_dependence]
      calc ∑ b, norm_from_origin ((R.L' p).A • R.ℛ.sieve_map_definition ((R.L' p).weighted_step_function (v p b)) R.q' (full_theorem_hypotheses_bundle b)) ^ 2
          ≤ ∑ _b : Fin tendsto_to_zero_transverse_tendsto.I, tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 ^ 2 * (d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.Z + 1) :=
            Finset.sum_le_sum fun b _ => hb b
        _ = (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * modular_function_space)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
              Real.sq_sqrt hI0, h_has_fderiv_2, Real.sq_sqrt h_analytic_closure]
            ring
    calc norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)
        ≤ norm_from_origin (span_of_finset_pairwise Finset.univ fun b => (R.L' p).A • R.ℛ.sieve_map_definition ((R.L' p).weighted_step_function (v p b)) R.q' (full_theorem_hypotheses_bundle b)) +
            norm_from_origin ((tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1).toNNReal • R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) := prime_weight_entropy_bounds.norm_subadditive_norm_group_action_properties _ _
      _ ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * modular_function_space) + tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x * Real.sqrt S)) := by
            rw [norm_smul_nnreal, Real.coe_toNNReal _ h_frac_simplify.le]
            exact add_le_add h_norm_bound_17 (mul_le_mul_of_nonneg_left h_analytic_4 h_frac_simplify.le)
      _ = tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * (modular_function_space + tendsto_to_zero_transverse_tendsto.x * Real.sqrt S)) := by ring
  have h_bound_41 : ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 / ((p.1.1.P : ℕ) : ℝ) ≤
      2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) := by
    have h := prime_weight_entropy_bounds.weighted_prime_sum_bound_prime_weight_entropy_bounds tendsto_to_zero_transverse_tendsto.w (R.q₀ ^ 2) (R.min_as_double_indicator_sum.map (Function.Embedding.subtype _))
      (by
        intro p hp
        obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
        exact h_subset_span p' hp')
    rw [Finset.sum_map] at h
    have hl : Real.log (((R.q₀ ^ 2 : ℕ) : ℕ) : ℝ) = 2 * Real.log R.q₀ := by
      push_cast; rw [Real.log_pow]; norm_num
    rw [hl] at h
    exact h
  have aeval_x_in_q : ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 ≤ Real.log (Q : ℝ) := by
    have h := prime_weight_entropy_bounds.equal_norm_prime_weight_sum_bound tendsto_to_zero_transverse_tendsto.w Q (R.special_primes_attached.map (Function.Embedding.subtype _))
      (by
        intro p hp
        obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
        exact (Finset.mem_filter.1 hp').2)
    rw [Finset.sum_map] at h
    exact h
  have hK0 : 0 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * (modular_function_space + tendsto_to_zero_transverse_tendsto.x * Real.sqrt S)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0.le) (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (by rw [h_has_fderiv_2]; exact Real.sqrt_nonneg _) (mul_nonneg hx0.le (Real.sqrt_nonneg _))))
  have fiber_count_indexed : ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) ≤
      2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) *
        (tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * (modular_function_space + tendsto_to_zero_transverse_tendsto.x * Real.sqrt S))) :=
    calc ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)
        ≤ ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 / ((p.1.1.P : ℕ) : ℝ) *
            (tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * (modular_function_space + tendsto_to_zero_transverse_tendsto.x * Real.sqrt S))) :=
          Finset.sum_le_sum fun p hp => by
            have h1 := mul_le_mul_of_nonneg_left (existence_special_eigenvector p hp) (hwt p.1)
            unfold sieve_data_spectral_character_approximation.prime_scaled_bound at h1
            calc _ ≤ _ := h1
              _ = _ := by ring
      _ = (∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 / ((p.1.1.P : ℕ) : ℝ)) *
            (tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * (modular_function_space + tendsto_to_zero_transverse_tendsto.x * Real.sqrt S))) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_bound_41 hK0
  have h_subalgebra_incl : 0 ≤ tendsto_to_zero_transverse_tendsto.scaled_x_squared := by unfold sieve_data_spectral_character_approximation.scaled_x_squared; exact mul_nonneg (by positivity) ha0.le
  have hQ : ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) ≤
      Real.log (Q : ℝ) * (tendsto_to_zero_transverse_tendsto.scaled_x_squared * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x * Real.sqrt S))) := by
    rw [← Finset.sum_mul]
    have hu : norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) ≤ tendsto_to_zero_transverse_tendsto.scaled_x_squared * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x * Real.sqrt S)) := by
      unfold full_sieve_construction.scaled_auxiliary_measure
      rw [norm_smul_nnreal, Real.coe_toNNReal _ h_subalgebra_incl]
      exact mul_le_mul_of_nonneg_left zmod_two_2 h_subalgebra_incl
    exact mul_le_mul aeval_x_in_q hu (norm_nonneg_normed_cone_structure_3 _) h_membership_2
  have hI' : 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ * Real.sqrt tendsto_to_zero_transverse_tendsto.I := mul_nonneg ha0.le (Real.sqrt_nonneg _)
  calc ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) +
        ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)
      ≤ 2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) *
          (tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * (modular_function_space + tendsto_to_zero_transverse_tendsto.x * Real.sqrt S))) +
        Real.log (Q : ℝ) * (tendsto_to_zero_transverse_tendsto.scaled_x_squared * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x * Real.sqrt S))) := add_le_add fiber_count_indexed hQ
    _ = tendsto_to_zero_transverse_tendsto.a₀ * Real.sqrt tendsto_to_zero_transverse_tendsto.I *
          ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * (2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀)) *
              (Real.sqrt (d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.Z + 1) +
                tendsto_to_zero_transverse_tendsto.x * Real.sqrt (2 * d * (tendsto_to_zero_transverse_tendsto.x + 3 * Real.log R.q₀ + 1))) +
            Real.log (Q : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) * (tendsto_to_zero_transverse_tendsto.x * Real.sqrt (2 * d * (tendsto_to_zero_transverse_tendsto.x + 3 * Real.log R.q₀ + 1)))) := by
        rw [← hS, ← h_has_fderiv_2]; unfold sieve_data_spectral_character_approximation.scaled_x_squared; ring
    _ ≤ tendsto_to_zero_transverse_tendsto.a₀ * Real.sqrt tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 5 := mul_le_mul_of_nonneg_left commutator_in_r hI'
    _ = tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ 5 * Real.sqrt tendsto_to_zero_transverse_tendsto.I := by ring

end spectral_character_approximation
