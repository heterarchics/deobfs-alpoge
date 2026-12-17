module
public import Proofs.good_section_reindex_nonzero
public import Proofs.galois_approx_bound
public import Proofs.approximating_matrix_exists
public import Proofs.field_sieve_approximation_3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ} [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2]

namespace field_section_construction

namespace field_main_bound_validity

theorem field_main_bound (hH : uniform_nonempty_property L) (hR : local_uniqueness_property L) :
    ∃ cF : ℕ, ∀ {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ}
      [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2] (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : sieve_parameter_context, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.scale_params_2.T → w.full_approximation_property_field_sieve_construction cF s D.g →
    ∀ (J : ∀ α, w.valuation_lifting s (D.M α) (fun τ' => (combine_valuations D.σ (D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)) ((D.amf_construction α).truncated_function_extension (D.iA α)) τ').iterative_join)) (α : κ) (Y : product_finite_type → vec_mod_q w.D (D.M α)), uniform_random_variable Y →
      inner_product_form (w.product_over_galois_family (J α) Y) (kernel_quotient_path_construction w.W fun o => basis_repr_to_zmod (w.basis_poly_term 1) D.N₀ (w.twisted_module_map 1 Y o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.lift_fiber_construction hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ bounding_function_computation_height_and_lattice_definitions _ rho_image_in_ball_2 _ D hcF hk hc s hsn hsY h_mul_le_26 sieve_card_bound J α Y h_det_is_unit_2
  have analytic_approx : (1 : ℝ) ≤ D.sc.T := le_trans (by norm_num) D.sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < D.sc.T := lt_of_lt_of_le (by norm_num) D.sc.sc_T_lower_bound
  have h_boundary_result : s.T = D.sc.T ^ k := h_mul_le_26.trans D.scaled_config_compat.2.2.2.2.1
  have h_t_upper_bound : D.sc.T ≤ s.T := by rw [h_boundary_result]; exact le_self_pow₀ analytic_approx (by omega)
  have orthogonality_condition : k * cf ≤ c := le_trans (Nat.mul_le_mul_left k hcF) (le_trans (Nat.le_succ _) hc)
  obtain ⟨⟨⟨_, _⟩, _, _, h_bound_122, _⟩, _⟩ := D.beta_T_bounds
  have one_le_exp_beta : 1 ≤ D.g.β := le_trans (one_le_pow₀ analytic_approx) h_bound_122
  have beta_in_t : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ (D.q₀ : ℕ) := by exact_mod_cast D.q₀.2.one_lt.le
  have hu1 : (1 : ℝ) ≤ D.u α := by
    refine le_trans ?_ (D.tendsto_bound α)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ analytic_approx)
      (Real.one_le_rpow integral_valued_implies_bounded_denominator (div_nonneg (by positivity) (Nat.cast_nonneg _)))
  obtain ⟨h_one_le_pow_13, is_match_at, weighted_sum_bound_sieve_approximation_implications⟩ := D.tiles α
  obtain ⟨C, hC⟩ := existence_of_approximating_matrix (D.amf_construction α) D.σ (n := s.n) D.lower_monotone_in_level h_one_le_pow_13 is_match_at weighted_sum_bound_sieve_approximation_implications (D.amf_construction_eq α) (D.h_amf_zero α)
    (by rw [hsn]; exact D.construction_degree_le α) s.n_at_least_one
  have h_threshold_pos : Real.exp ((D.Lp : ℝ) * D.g.η) ≤ ((D.p₀.1.P : ℕ) : ℝ) * (1 - 1 / s.T) := by
    rw [D.proj_p_eq_q]
    refine D.exp_upper_bound_4.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 1 / s.T ≤ 1 / D.sc.T := one_div_le_one_div_of_le valuation_subring_integral h_t_upper_bound
    linarith
  have hst : ∀ τ', (combine_valuations D.σ (D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)) ((D.amf_construction α).truncated_function_extension (D.iA α)) τ').iterative_join =
      (C.S ((D.amf_construction α).n + 1) τ').iterative_join := by
    intro τ'
    funext m μ
    unfold CoefficientData.iterative_join
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hC τ', C.phi_factorization]
    rfl
  have : NeZero (D.N₀ * D.u α) := m_alpha_ne_zero D α
  let J' : w.valuation_lifting s (D.N₀ * D.u α) (fun τ' => ((C.mono h_threshold_pos).S ((D.amf_construction α).n + 1) τ').iterative_join) :=
    fun τ' => Classical.choose (additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.field_sieve_data.replace_function_preserves_Y w (J α τ') (hst τ'))
  have hJ' : ∀ τ', (J' τ').Y = (J α τ').Y := fun τ' =>
    Classical.choose_spec (additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.field_sieve_data.replace_function_preserves_Y w (J α τ') (hst τ'))
  have h_measurable_field : w.product_over_galois_family J' Y = w.product_over_galois_family (J α) Y := by
    unfold main_construction_data_additive_combinatorics_sieve.product_over_galois_family
    simp only [hJ']
  rw [← h_measurable_field]
  refine hcf w s D.g sieve_card_bound D.p₀ ?_ ?_ ((D.amf_construction α).n + 1) 1 D.σ ?_ (C.mono h_threshold_pos) D.N₀ (D.u α) ?_ ?_ ?_ ?_ ?_ J' Y h_det_is_unit_2
  · rw [D.proj_p_eq_q]; exact D.frob_density_one
  · rw [D.proj_p_eq_q]; exact D.q_le_two_x.trans h_t_upper_bound
  · have := D.construction_degree_le α
    omega
  · show 1 ≤ ∏ Q ∈ D.Qs, (Q : ℕ)
    exact Nat.succ_le_of_lt (Finset.prod_pos fun (Q : Nat.Primes) _ => Q.2.pos)
  · rw [D.proj_p_eq_q]
    show Nat.Coprime (∏ Q ∈ D.Qs, (Q : ℕ)) _
    exact Nat.Coprime.prod_left fun Q hQ =>
      (Nat.coprime_primes Q.2 D.q₀.2).2 fun h => (D.h_good_bounds Q hQ).2.1 (Subtype.ext h)
  · rw [D.proj_p_eq_q]
    refine le_trans ?_ (D.tendsto_bound α)
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [h_boundary_result, ← pow_mul]
    exact pow_le_pow_right₀ analytic_approx orthogonality_condition
  · rw [hsY, hsn, h_boundary_result]
    have h0 := D.h_approx_bound_27
    have reduce_polynomial_identity_to_S : (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
      calc (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2))
          ≤ ((D.g.β * D.sc.T) ^ k) ^ (cf * (D.sc.n + 2)) := by
            refine pow_le_pow_left₀ (mul_nonneg D.g.beta_pos_x.le (pow_nonneg valuation_subring_integral.le _)) ?_ _
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by omega)) (pow_nonneg valuation_subring_integral.le _)
        _ = (D.g.β * D.sc.T) ^ (k * (cf * (D.sc.n + 2))) := by rw [← pow_mul]
        _ ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
            pow_le_pow_right₀ beta_in_t (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ orthogonality_condition)
    have hN : ((D.N₀ : ℕ) : ℝ) ≤ ((D.N₀ * D.u α : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    have hA : 0 ≤ (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) :=
      pow_nonneg (mul_nonneg D.g.beta_pos_x.le (pow_nonneg valuation_subring_integral.le _)) _
    rcases le_or_gt 0 (D.sc.Y ^ D.sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left reduce_polynomial_identity_to_S hY) (le_trans h0 hN)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY.le hA) (Nat.cast_nonneg _)
  · have hm0 : 1 ≤ w.m0 := Nat.one_le_iff_ne_zero.2 (m0_ne_zero D).out
    have hv₁ : 1 ≤ D.v₁ := Nat.one_le_iff_ne_zero.2 (v1_ne_zero D).out
    have hv' : 1 ≤ D.v' α := Nat.one_le_iff_ne_zero.2 (v_prime_alpha_ne_zero D α).out
    have e : rho_image_in_ball_2 = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α * D.v₁ * D.v' α :=
      (D.rho_image_in_ball α).trans (congrArg (· * D.v' α) (D.bounding_formula α))
    have hle : D.N₀ * D.u α ≤ rho_image_in_ball_2 := by
      refine le_of_le_of_eq ?_ e.symm
      calc D.N₀ * D.u α = 1 * D.N₀ * D.u α * 1 * 1 := by ring
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ * D.v' α :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0 le_rfl) le_rfl) hv₁) hv'
    have hpos : (0 : ℝ) < ((D.N₀ * D.u α : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have nonvanishing_log_representation : Real.log ((D.N₀ * D.u α : ℕ) : ℝ) ≤ Real.log (rho_image_in_ball_2 : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast hle)
    calc (Fintype.card w.D : ℝ) * Real.log ((D.N₀ * D.u α : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (rho_image_in_ball_2 : ℝ) := mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _)
      _ ≤ D.z := D.card_log_bound_5
      _ ≤ D.sc.T := D.kappa_z_bound
      _ ≤ s.T := h_t_upper_bound


theorem field_component_validity (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2) (X : κ × Fin D.N → product_finite_type → vec_mod_q w.D rho_image_in_ball_2)
    (hX : uniform_random_variable (fun o i => X i o)) (i : κ × Fin D.N) : uniform_random_variable (reindex_X_x D X i) := by
  haveI := m0_ne_zero D
  have hA : ∀ j : κ × Fin D.N, bounding_function_computation_height_and_lattice_definitions j.1 = w.m0 * D.M j.1 * D.v₁ := fun j => by
    rw [D.bounding_formula j.1]
    show _ = w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u j.1) * D.v₁
    ring
  have hq : ∀ j : κ × Fin D.N, rho_image_in_ball_2 = bounding_function_computation_height_and_lattice_definitions j.1 * D.v' j.1 := fun j => D.rho_image_in_ball j.1
  have ht := additive_combinatorics_sieve.Field.indexed_triple_decomposition_measurable (M := fun j : κ × Fin D.N => D.M j.1)
    (v' := fun j : κ × Fin D.N => D.v' j.1) (bounding_function_computation_height_and_lattice_definitions := fun j : κ × Fin D.N => bounding_function_computation_height_and_lattice_definitions j.1) hA hq hX
  have hi := (indep_pi_iff.1 ht).1 i
  exact (indep_pair_iff_probabilistic_independence_bounds_3 (E := reindex_X_x D X i)
    (E' := fun o => split_high_low w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o))).1 hi |>.1

end field_main_bound_validity

theorem field_component_bound (hH : uniform_nonempty_property L) (hR : local_uniqueness_property L) :
    ∃ cF : ℕ, ∀ {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ}
      [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2] (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : sieve_parameter_context, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.scale_params_2.T → w.full_approximation_property_field_sieve_construction cF s D.g →
    ∀ (J : ∀ α, w.valuation_lifting s (D.M α) (fun τ' => (combine_valuations D.σ (D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)) ((D.amf_construction α).truncated_function_extension (D.iA α)) τ').iterative_join)) (X : κ × Fin D.N → product_finite_type → vec_mod_q w.D rho_image_in_ball_2), uniform_random_variable (fun o i => X i o) →
    ∀ i : κ × Fin D.N,
      inner_product_form (w.product_over_galois_family (J i.1) (reindex_X_x D X i)) (kernel_quotient_path_construction w.W fun o => basis_repr_to_zmod (w.basis_poly_term 1) D.N₀ (w.twisted_module_map 1 (reindex_X_x D X i) o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := field_main_bound_validity.field_main_bound hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ bounding_function_computation_height_and_lattice_definitions _ rho_image_in_ball_2 _ D hcF hk hc s hsn hsY h_mul_le_26 sieve_card_bound J X hX i
  exact hcf D hcF hk hc s hsn hsY h_mul_le_26 sieve_card_bound J i.1 (reindex_X_x D X i) (field_main_bound_validity.field_component_validity D X hX i)

end field_section_construction
end additive_combinatorics_sieve.Field.field_galois_approximation
