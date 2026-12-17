module

public import Proofs.component_vector_construction
public import Proofs.large_param_existence_2
public import Proofs.approximation_error_bounds_6
public import Proofs.shear_matrix_equidistribution
public import Proofs.projection_contraction_props

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace distance_triangle_fiberwise_injectivity

theorem eq_distance_triangle_fiberwise_injectivity {K s : ℕ} {ψ : ℕ → ℕ} {η β₀ t : ℝ} (hη : 0 < η)
    (hs : (s : ℝ) * η + β₀ ≤ K * η) (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) :
    stepped_function_value η (fun j => (ψ j : ℝ)) s (((K : ℝ) - t) * η) = (shifted_reversed_index K s ψ (⌈t⌉ - 1) : ℝ) := by
  have from_membership : ((⌈t⌉ - 1 : ℤ) : ℝ) < t := by
    have := Int.ceil_lt_add_one t
    push_cast
    linarith
  have transfer_prop_a : t ≤ ((⌈t⌉ - 1 : ℤ) : ℝ) + 1 := by
    have := Int.le_ceil t
    push_cast
    linarith
  set k : ℤ := ⌈t⌉ - 1 with hk
  have pair_fst_arg : (((K : ℝ) - t) * η - s * η) / η = (K : ℝ) - t - s := by
    rw [← sub_mul, mul_div_cancel_right₀ _ hη.ne']
  unfold stepped_function_value shifted_reversed_index
  split_ifs with h1 h2 h2
  · rw [pair_fst_arg]
    have hm0 : 0 ≤ (K : ℤ) - 1 - s - k := by omega
    have h_abs_m_eq : ((((K : ℤ) - 1 - s - k).toNat : ℕ) : ℝ) = (K : ℝ) - 1 - s - k := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
      push_cast
      ring
    have hfl : ⌊(K : ℝ) - t - s⌋₊ = ((K : ℤ) - 1 - s - k).toNat := by
      have h_one_le_m0 : (0 : ℝ) ≤ (K : ℝ) - 1 - s - k := by
        have := (Int.cast_le (R := ℝ)).mpr hm0
        push_cast at this
        linarith
      rw [Nat.floor_eq_iff (by linarith)]
      rw [h_abs_m_eq]
      constructor <;> linarith
    rw [hfl]
  · have height_one_spectrum_of_maximal : t ≤ (K : ℝ) - s := by
      have := (mul_le_mul_iff_of_pos_right hη).mp (by linarith [h1] : (s : ℝ) * η ≤ ((K : ℝ) - t) * η)
      linarith
    have h_k_le_d : (k : ℝ) < (K : ℝ) - s := by linarith
    have h_k_z_eq : k < (K : ℤ) - s := by exact_mod_cast h_k_le_d
    have h_k_neg : k < 0 := by omega
    have h_power_bound_15 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have hpos : 0 ≤ (K : ℝ) - t - s := by linarith
    have hψ : ψ ⌊(((K : ℝ) - t) * η - s * η) / η⌋₊ = 0 := by
      apply hz
      rw [pair_fst_arg]
      have hlt := Nat.lt_floor_add_one ((K : ℝ) - t - s)
      have : ((K : ℝ) - s) * η < ((⌊(K : ℝ) - t - s⌋₊ : ℝ) + 1) * η :=
        (mul_lt_mul_iff_of_pos_right hη).mpr (by linarith)
      nlinarith
    simp [hψ]
  · exfalso
    apply h1
    have h_k_z_eq : k + 1 ≤ (K : ℤ) - s := by omega
    have h_k_le_d : (k : ℝ) + 1 ≤ (K : ℝ) - s := by exact_mod_cast h_k_z_eq
    nlinarith
  · simp

theorem counting_function_identity_distance_triangle_fiberwise_injectivity {K s : ℕ} {ψ : ℕ → ℕ} {h η x β₀ : ℝ} (hh : 0 < h) (hx : 0 < x) (hη : 0 < η)
    (hK : (K : ℝ) * η = Real.log x) (hs : (s : ℝ) * η + β₀ ≤ Real.log x)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) :
    grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index K s ψ)) h η = indicator_def (h * x) (stepped_function_value η (fun j => (ψ j : ℝ)) s) := by
  funext j μ
  unfold grid_function_type.iterative_join indicator_def grid_function_type.exists_J_prime_halved
  by_cases hμ : 0 < μ
  · have hu : Real.log (h * x / μ) = ((K : ℝ) - Real.log (μ / h) / η) * η := by
      have e : h * x / μ = x / (μ / h) := by field_simp
      rw [e, Real.log_div hx.ne' (div_pos hμ hh).ne', sub_mul, hK, div_mul_cancel₀ _ hη.ne']
    rw [hu, eq_distance_triangle_fiberwise_injectivity hη (by rw [hK]; exact hs) hz]
    simp only [hμ, true_and, if_true, Nat.cast_lt]
  · simp [hμ]

theorem eval_eq_of_eq_data {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {q : ℕ} [NeZero q]
    {a b : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (e : a = b) (J : w.valuation_lifting sc q a) (X : product_finite_type → vec_mod_q w.D q) :
    w.product_over_galois_family (e ▸ J : w.valuation_lifting sc q b) X = w.product_over_galois_family J X := by
  subst e
  rfl

theorem a_measurable {N D : Type} [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q]
    (X : N → product_finite_type → vec_mod_q D q) (hX : uniform_random_variable fun o ν => X ν o) (ν : N) : uniform_random_variable (X ν) := by
  have h₁ := spectral_character_approximation.matrix_word_data.composition_preserves_property_predicate_height_bounds
    (spectral_character_approximation.matrix_word_data.equiv_is_valid (Equiv.piSplitAt ν (fun _ => vec_mod_q D q))) _ hX
  exact spectral_character_approximation.matrix_word_data.composition_preserves_property_predicate_height_bounds spectral_character_approximation.matrix_word_data.prod_fst_is_valid _ h₁

theorem existence_of_threshold_distance_triangle_fiberwise_injectivity (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
    ∀ X : Fin tendsto_to_zero_transverse_tendsto.N → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q, uniform_random_variable (fun o ν => X ν o) → ∀ ν : Fin tendsto_to_zero_transverse_tendsto.N,
      dist (tendsto_to_zero_transverse_tendsto.w.product_over_galois_family (tendsto_to_zero_transverse_tendsto.J ν) (X ν)) (R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν))) tendsto_to_zero_transverse_tendsto.q (X ν)) ≤
        R.sc'.e * R.sc'.T ^ 2 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max x₁ 3, fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  intro X hX ν
  obtain ⟨-, -, -, h_main_2, h_sieve_bound_4, -⟩ := hx₁ tendsto_to_zero_transverse_tendsto R (le_trans (le_max_left _ _) hx)
  have hx3 : 3 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have h_sc_lower_bound := tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound
  have hc1 : 1 ≤ c := le_trans R.c_h_lower_bound R.ch_le_c
  have h_continuous_3 : 1 ≤ tendsto_to_zero_transverse_tendsto.sc.T ^ c := one_le_pow₀ (by linarith)
  have norm_le_one_2 : 1 ≤ tendsto_to_zero_transverse_tendsto.h := le_trans h_continuous_3 tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have hη : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have smear_eq_sum_elim : (fun τ' => grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index tendsto_to_zero_transverse_tendsto.K (tendsto_to_zero_transverse_tendsto.start ν) (tendsto_to_zero_transverse_tendsto.ψ ν τ'))) tendsto_to_zero_transverse_tendsto.h tendsto_to_zero_transverse_tendsto.η) =
      galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) := by
    funext τ
    exact counting_function_identity_distance_triangle_fiberwise_injectivity (by linarith) hx0 hη tendsto_to_zero_transverse_tendsto.frame_K_transformation (tendsto_to_zero_transverse_tendsto.sup_exp_bound_upper_bound ν) (fun j hj => tendsto_to_zero_transverse_tendsto.ψ_zero ν τ j hj)
  have nonvanishing_log_representation : 1 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hm : tendsto_to_zero_transverse_tendsto.sc.n ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by
    rw [tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq]
    unfold sieve_data_spectral_character_approximation.log_sq_ceiling
    exact Nat.ceil_mono (le_mul_of_one_le_right hx0.le (one_le_pow₀ nonvanishing_log_representation))
  have hd : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.τ * R.sc'.lo := by
    rw [R.h_lo_eq]
    have hD := tendsto_to_zero_transverse_tendsto.w.card_D_le_bound
    have hD1 : (1 : ℝ) ≤ Fintype.card tendsto_to_zero_transverse_tendsto.w.D := by exact_mod_cast tendsto_to_zero_transverse_tendsto.w.card_D_pos
    have supported_by_k_3 : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    have rank_subset_le := Real.log_le_sub_one_of_pos hx0
    have h_prod_ne_zero : tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.sc.T :=
      le_trans (le_self_pow₀ (by linarith) (by omega)) tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.sc_T_lower_bound
    have h_mem_t : 1 ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T := by nlinarith
    have hlo : tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T ≤ tendsto_to_zero_transverse_tendsto.sc.lo :=
      le_trans (le_self_pow₀ h_mem_t (by omega)) tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.lower_endpoint_bound
    have hτ := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.t_bound
    have H_product_rule : 100 * tendsto_to_zero_transverse_tendsto.sc.T ^ 2 ≤ tendsto_to_zero_transverse_tendsto.sc.τ * tendsto_to_zero_transverse_tendsto.sc.lo := by
      have e : 100 * tendsto_to_zero_transverse_tendsto.sc.T ^ 2 = 100 * tendsto_to_zero_transverse_tendsto.sc.T * tendsto_to_zero_transverse_tendsto.h⁻¹ * (tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T) := by
        field_simp
      rw [e]
      exact mul_le_mul hτ hlo (by linarith) tendsto_to_zero_transverse_tendsto.sc.tau_positive_2.le
    nlinarith [tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.bound_le_S]
  have key := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.approximation_error_bound_sieve_independence_approximation R.ℛ (scale_params_3 := tendsto_to_zero_transverse_tendsto.sc) R.omega_eq_2.symm R.h_lo_eq.symm R.Y'_eq.symm hm R.linear_log_cubic_bound hd
    (smear_eq_sum_elim ▸ tendsto_to_zero_transverse_tendsto.J ν : tendsto_to_zero_transverse_tendsto.w.valuation_lifting tendsto_to_zero_transverse_tendsto.sc tendsto_to_zero_transverse_tendsto.q (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)))) (by have := R.nat_matrix_to_real_2; omega)
    (h_main_2 (.inl ν)) h_sieve_bound_4 (a_measurable X hX ν)
  rwa [eval_eq_of_eq_data] at key

end distance_triangle_fiberwise_injectivity

end spectral_character_approximation
