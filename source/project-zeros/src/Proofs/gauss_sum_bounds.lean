module
public import Proofs.approximation_error_bounds_2
public import Proofs.trunc_indicator_sum
public import Proofs.lipschitz_entropy_lower_bound
public import Proofs.sieve_averaged_lower_bound
public import Proofs.prime_power_partition
public import Proofs.modular_approximation_bound
public import Proofs.tower_statistical_proximity
public import Proofs.sieve_main_construction
public import Proofs.additive_sieve_properties
public import Proofs.weighted_integral_cone
public import Proofs.zmod_lift_independence
public import Proofs.sieve_constant_bounds
public import Proofs.lattice_recurrence_approximation
public import Proofs.modular_lift_approximations
public import Proofs.crt_lattice_reconstruction

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem character_sum_log_bound {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} (hX : uniform_random_variable X)
    {Γ : Type} (f : ZMod q → Γ) {T : ℝ} (hT : Real.log q ≤ T) : norm_from_origin (kernel_quotient_path_construction W fun ω => f (X ω)) ≤ √T := by
  have hL : Loc X := hX.1
  have h_intro_11 : Loc fun ω => f (X ω) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have h_sum_elim_eq : measurable_wrt (fun ω => f (X ω)) X := fun ω ω' h => by simp only [h]
  have h1 := norm_sq_W_eq_H (W := W) h_intro_11
  have h2 := inner_W_eq_H (W := W) hL h_sum_elim_eq
  have h3 := norm_sq_W_eq_H (W := W) hL
  have h4 : H X = Real.log q := by rw [hX.H, ZMod.card]
  have hcs := inner_le_norm_mul_norm_normed_cone_structure_3 (kernel_quotient_path_construction W X) (kernel_quotient_path_construction W fun ω => f (X ω))
  have h_squared_norm_mul : norm_from_origin (kernel_quotient_path_construction W fun ω => f (X ω)) ≤ norm_from_origin (kernel_quotient_path_construction W X) := by
    rcases (norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction W fun ω => f (X ω))).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg_normed_cone_structure_3 _
    · nlinarith [le_abs_self (inner_product_form (kernel_quotient_path_construction W X) (kernel_quotient_path_construction W fun ω => f (X ω))), norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction W X)]
  calc norm_from_origin (kernel_quotient_path_construction W fun ω => f (X ω)) ≤ norm_from_origin (kernel_quotient_path_construction W X) := h_squared_norm_mul
    _ = √(H X) := by rw [← h3, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
    _ ≤ √T := Real.sqrt_le_sqrt (by rw [h4]; exact hT)

theorem zmod_val_div_pow_bound {p a n' : ℕ} [NeZero p] (hn : n' ≤ a) (x : ZMod (p ^ a)) : x.val / p ^ n' < p ^ (a - n') :=
  Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' hn]; exact ZMod.val_lt x)

theorem zmod_truncation_sum_invariance {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {p a n' : ℕ} [NeZero p] (hn : n' ≤ a)
    (X : product_finite_type → ZMod (p ^ a)) : kernel_quotient_path_construction W (fun ω => (X ω).val / p ^ n') =
      kernel_quotient_path_construction W (fun ω => (((X ω).val / p ^ n' : ℕ) : ZMod (p ^ (a - n')))) := by
  refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => by simp only [h])
  have h' := congrArg ZMod.val h
  simp only [ZMod.val_natCast_of_lt (zmod_val_div_pow_bound hn _)] at h'
  exact h'

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.transport_Y_invariant (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.field_sieve_data sc q a) : (h ▸ J).Y = J.Y := by
  subst h; rfl

theorem lift_fiber_construction (hH : uniform_nonempty_property) (hR : local_uniqueness_property) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : flat_sequence g Lp), t.n ≤ sc.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) →
    ∀ (k n' : ℕ), t.n ≤ n' → n' ≤ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k →
      ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.field_sieve_data sc ((q₀ : ℕ) ^ k) (t.trunc t.n).iterative_join) (X : product_finite_type → ZMod ((q₀ : ℕ) ^ k)), uniform_random_variable X →
      inner_product_form (J.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc.T := by
  obtain ⟨nat_matrix_to_real, a_jl_decomposition⟩ := modular_data_structure.field_cone_final_bound hR
  obtain ⟨cS, hS⟩ := main_iteration_step_field_galois_approximation_2 hH nat_matrix_to_real
  refine ⟨max cS 6, ?_⟩
  intro w sc g sieve_card_bound q₀ hq₀ Lp t alternative_bound_from_bundle_holds h_ball_bound_2 k n' hn' norm_bound_10 ideal_restriction_norm_bound bound_monotone_exponent J X hX
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have mono_estimate : main_hypothesis_bundle_main_sieve_estimate 6 sc g := main_hypothesis_bundle_main_sieve_estimate.mono (le_max_right _ _) sieve_card_bound
  have h_log_inverse_eq : Real.log (((q₀ : ℕ) ^ k : ℕ) : ℝ) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_le_iff_le_exp (pow_pos (by exact_mod_cast q₀.2.pos) k)]; exact bound_monotone_exponent
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ √sc.T :=
    character_sum_log_bound _ hX (fun x => x.val / (q₀ : ℕ) ^ n') h_log_inverse_eq
  rcases Nat.eq_zero_or_pos t.n with h0 | hpos
  · have he : sc.e ≤ (sc.T ^ 6)⁻¹ := mono_estimate.1.1
    have he0 : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
    have hz : (t.trunc t.n).iterative_join = 0 := by
      funext m μ
      simp [CoefficientData.iterative_join, flat_sequence.trunc, h0]
    have hg := main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w J hX
    have h_val_bound_8 : weighted_integral_sum_additive_combinatorics_sieve sc.n (t.trunc t.n).iterative_join (t.trunc t.n).iterative_join = 0 := by
      rw [hz]; simp [weighted_integral_sum_additive_combinatorics_sieve]
    rw [h_val_bound_8, sub_zero] at hg
    have hn2 : norm_from_origin (J.Y X) ^ 2 ≤ 100 * sc.e * sc.T := le_trans (le_abs_self _) hg
    have h_ramification_tower : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    have disjoint_not_mem : norm_from_origin (J.Y X) ≤ √(100 * sc.e * sc.T) := by
      rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 (J.Y X))]; exact Real.sqrt_le_sqrt hn2
    have iterated_tower_bounds_2 : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have key : 100 * sc.e * sc.T * sc.T * sc.T ^ 2 ≤ 1 := by
      calc 100 * sc.e * sc.T * sc.T * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
        _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 4) := mul_le_mul_of_nonneg_right iterated_tower_bounds_2 (by positivity)
        _ = sc.e * sc.T ^ 6 := by ring
        _ ≤ 1 := h_ramification_tower
    calc inner_product_form (J.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω => (X ω).val / (q₀ : ℕ) ^ n')
        ≤ |inner_product_form (J.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω => (X ω).val / (q₀ : ℕ) ^ n')| := le_abs_self _
      _ ≤ norm_from_origin (J.Y X) * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω => (X ω).val / (q₀ : ℕ) ^ n') := inner_le_norm_mul_norm_normed_cone_structure_3 _ _
      _ ≤ √(100 * sc.e * sc.T) * √sc.T := mul_le_mul disjoint_not_mem log_lead_exists (norm_nonneg_normed_cone_structure_3 _) (Real.sqrt_nonneg _)
      _ = √(100 * sc.e * sc.T * sc.T) := (Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) he0) h_t_pos_2.le) _).symm
      _ ≤ √((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt (by
          rw [div_pow, one_pow, le_div_iff₀ (by positivity)]; exact key)
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  · have mono_full_approx : main_hypothesis_bundle_main_sieve_estimate cS sc g := main_hypothesis_bundle_main_sieve_estimate.mono (le_max_left _ _) sieve_card_bound
    have h_beta_le_pow_six : sc.T ^ 6 ≤ g.β := mono_estimate.2.2.2.1
    have beta_in_t : 1 ≤ g.β * sc.T := by
      have h1 : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    have log_height_nonneg : 0 ≤ sc.Y := by linarith [sc.Y_lower_bound_seven]
    have power_bound_inequality : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg log_height_nonneg _)) ideal_restriction_norm_bound
    obtain ⟨sc', L, G₀, e₀, ε₀, κ, extended_configuration_data, lie_exp_nilpotent_decomposition, h_witt, hq, struct_factor_bound_def, hk, hT', hN1, hN2, hβ, coroot_commutes_with_other_e, h_nonneg_expression, hκ, h_bound_40e, hω, hn, hlo,
      hY, h_indep_family_2, hee, h_iso, tau_in_coset, height_product_bound_height_invariance_and_dependence, hnorm, h_norm_bound_35, J', hJ'⟩ :=
      hS w sc g mono_full_approx q₀ hq₀ Lp t alternative_bound_from_bundle_holds hpos h_ball_bound_2 k power_bound_inequality bound_monotone_exponent
    subst hk
    subst hq
    have h_factorization_bound : 0 < L.n := struct_factor_bound_def ▸ hpos
    have scaled_bound_lower : L.n ≤ n' := struct_factor_bound_def ▸ hn'
    have imaginary_part_lower : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T := by
      simpa [Nat.cast_pow] using h_log_inverse_eq
    have h_log_height_nonneg_4 : uniform_random_variable (slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0)) := L.m_k_valid_for_k_le_n (Nat.zero_le _)
    have zero_character_bounded_denominator : 0 < (L.q₀ : ℕ) := L.q₀.2.pos
    have card_eq_fintype : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
      rw [ZMod.card]
      refine le_trans (Real.log_le_log (by positivity) ?_) imaginary_part_lower
      exact_mod_cast Nat.pow_le_pow_right zero_character_bounded_denominator (Nat.sub_le _ _)
    have loc_instance_2 : Loc fun ω =>
        (((slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) := by
      obtain ⟨I, hI⟩ := h_log_height_nonneg_4.1
      refine ⟨I, ?_⟩
      intro x y h
      simp only [hI h]
    have h_v_le_sub := le_trans (entropy_upper_bound_log_card loc_instance_2) card_eq_fintype
    have h_extra_19 := a_jl_decomposition w sc sc' g Lp t L G₀ e₀ ε₀ h_witt hT' hN1 hN2 hβ coroot_commutes_with_other_e h_factorization_bound imaginary_part_lower extended_configuration_data lie_exp_nilpotent_decomposition hnorm n' scaled_bound_lower norm_bound_10 κ h_nonneg_expression
      hκ (fun k _ main_result_q_submodule_and_formal_series => h_norm_bound_35 _ _ loc_instance_2 h_v_le_sub _ _ _ (L.m_k_valid_for_k_le_n main_result_q_submodule_and_formal_series.le))
    obtain ⟨J₁, hJ₁⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w J hω hn hlo hY h_indep_family_2 hee h_iso tau_in_coset height_product_bound_height_invariance_and_dependence
    have hst : (t.trunc t.n).iterative_join = (t.trunc L.n).iterative_join := by rw [struct_factor_bound_def]
    have pred_trace := tower_statistical_proximity w (hst ▸ J₁) J' hX h_log_height_nonneg_4
      (fun x => ((x.val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (le_trans card_eq_fintype h_indep_family_2)
    rw [main_construction_data_additive_combinatorics_sieve.field_sieve_data.transport_Y_invariant, hJ₁, hJ'] at pred_trace
    rw [zmod_truncation_sum_invariance _ norm_bound_10 X]
    calc _ ≤ _ := pred_trace
      _ ≤ 1 / (2 * sc.T) + 1 / (2 * sc.T) := add_le_add (by rw [inner_symm_normed_cone_structure]; exact h_extra_19) h_bound_40e
      _ = 1 / sc.T := by field_simp; ring

end additive_combinatorics_sieve
