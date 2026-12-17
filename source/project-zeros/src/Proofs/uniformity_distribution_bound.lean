module

public import Proofs.automorphism_energy
public import Proofs.reduction_approximation
public import Proofs.reduction_distance_bounds
public import Proofs.norm_triangle_sieve
public import Proofs.convolution_independence
public import Proofs.zmod_gauss_sum_decomposition
public import Proofs.approximation_construction_2
public import Proofs.galois_approximation_bounds_2
public import Proofs.zmod_lift_independence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem uniformity_preservation_under_transform {κ : Type} [Fintype κ] [DecidableEq κ] {q q' : ℕ} [NeZero q] [NeZero q']
    (X : product_finite_type → vec_mod_q w.D q') (set_mapped_x : κ → product_finite_type → vec_mod_q w.D q) (hU : uniform_random_variable (shifted_pair X fun o k => set_mapped_x k o)) :
    uniform_random_variable (shifted_pair X fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o) := by
  obtain ⟨hX, hY, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have hs := Indep.rel_update hY hXY.symm fun x : vec_mod_q w.D q' =>
    Equiv.addRight (fun _ : κ => basis_repr_to_zmod (w.basis_poly_term 1) q (-lift_vec_to_O (w.basis_poly_term 1) x))
  exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hs.1, hs.2.symm⟩

set_option maxHeartbeats 800000 in
theorem gray_code_list {κ : Type} [Fintype κ] [DecidableEq κ] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → bounded_measurable_function L)
    (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c) (hS : ∀ k, chain_and_tails_property w sc c B m (S k)) (hsum : chain_and_tails_property w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → automorphism_family_distance m (S k) (S l) = 0) (height_zero_one_bound_2 : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (hq : is_admissible_packing w sc m q) (hq' : is_admissible_packing w sc m q')
    (h_eq_q : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : product_finite_type → vec_mod_q w.D q') (set_mapped_x : κ → product_finite_type → vec_mod_q w.D q)
    (hU : uniform_random_variable (shifted_pair X fun o k => set_mapped_x k o)) :
    uniform_random_variable (shifted_pair X fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o) ∧
      dist ((span_of_finset_pairwise Finset.univ fun k => R.sieve_map_definition (S k) q (set_mapped_x k)) ⊞₂
          kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o))
        (R.sieve_map_definition (∑ k, S k) q' X ⊞₂ kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) ≤
        sc.e * sc.T ^ 2 * Fintype.card κ ∧
      inner_product_form (span_of_finset_pairwise Finset.univ fun k => R.sieve_map_definition (S k) q (set_mapped_x k))
                          (kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) ≤
        sc.e * sc.T ^ 4 * Fintype.card κ := by
  classical
  have hAU := uniformity_preservation_under_transform X set_mapped_x hU
  obtain ⟨hX, four_k_eq, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have h_proper_action_14 : ∀ k, uniform_random_variable (set_mapped_x k) := ((indep_pi_iff (E := set_mapped_x)).1 four_k_eq).1
  have h_loc_condition : Loc (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o) := (indep_pair_iff_probabilistic_independence_bounds_3.1 hAU).2.1.1
  have h_free_eval := (indep_pair_iff_probabilistic_independence_bounds_3.1 hAU).2.1
  obtain ⟨hm1, hmn, g, sieve_card_bound, h_card_le_iterate, -⟩ := id hsum
  have hn : (sieve_parameter_context.depth sc m).n = m := sieve_parameter_context.depth_n_equals_m hm1 hmn
  obtain ⟨-, hT', coroot_commutes_with_other_e, -⟩ := sieve_parameter_context.depth_preserves_fields sc m
  have hT := sc.sc_T_lower_bound
  have he0 := sc.chain_edge_lengths_positive
  have g_nonzero_tau := sc.tau_positive_2
  have h_ramification_tower : 0 ≤ sc.e * sc.T ^ 2 := by positivity
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc := w.card_D_le_bound
  have h_supported_by_k_2 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have h_case : w.supported_by_K_only ≤ (sieve_parameter_context.depth sc m).T :=
    (le_self_pow₀ h_supported_by_k_2 (by norm_num : (10 : ℕ) ≠ 0)).trans sieve_card_bound.2.2.2
  have opaque_X_property_from_group_data : w.tendsto_to_zero_transverse_tendsto (sieve_parameter_context.depth sc m).ω := sieve_card_bound.2.2.1.omega_is_valid
  have h_tower_bound_2 : (Fintype.card κ : ℝ) ≤ sc.T := hcard.trans (by
    calc sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_log_height_bound_2 : H (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o) ≤ sc.T ^ 2 := by
    refine (additive_combinatorics_sieve.entropy_upper_bound_log_card h_loc_condition).trans ?_
    have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have h_antidiag_card_bound : Real.log (Fintype.card (κ → vec_mod_q w.D q)) =
        Fintype.card κ * (Fintype.card w.D * Real.log q) := by
      simp [Fintype.card_fun, ZMod.card, Real.log_pow] <;> ring
    rw [h_antidiag_card_bound]
    calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log q) ≤ sc.T * sc.T :=
          mul_le_mul h_tower_bound_2 hq.2 (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  have hSt : ∀ k τ, decreasing_truncated_sequence_prop m (S k τ) ∧ ∀ j μ, S k τ j μ ≤ 1 := fun k τ => by
    obtain ⟨-, -, _, -, -, h_main_implication_2⟩ := hS k
    exact ⟨(h_main_implication_2 τ).1, (h_main_implication_2 τ).2.2⟩
  have h_gamma_bound_3 : ∀ i : κ × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc m).n (S i.1 i.2) := fun i => by
    rw [hn]; exact (hSt i.1 i.2).1
  have hle : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ ≤ 1 := fun i => (hSt i.1 i.2).2
  have h_sigma_prop_3 : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ = 0 ∨ S i.1 i.2 j μ = 1 := fun i => height_zero_one_bound_2 i.1 i.2
  have valuation_subring_integral : chain_and_tails_property w sc c B m (0 : bounded_measurable_function L) :=
    ⟨hm1, hmn, g, sieve_card_bound, h_card_le_iterate, fun τ => ⟨additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift.galois_approximation_and_cone_norm.base_case_and_polynomial_bound.base_case_base_case_and_polynomial_bound m,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => by simp⟩⟩
  obtain ⟨⟨-, term_dkpmwk⟩, -, -, h_bound_122, term_rcuemq, -⟩ := sieve_card_bound.1
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_bound_122
  have beta_ne_zero : 0 < g.β := by linarith
  have h_tau_fixed_2 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right term_dkpmwk beta_ne_zero.le
    rwa [inv_mul_cancel₀ beta_ne_zero.ne'] at this
  have h_product_ge_one : 1 ≤ g.β * sc.T := by nlinarith
  have h_beta_t_le_lo : g.β * sc.T ≤ sc.lo := by
    have := pow_le_pow_right₀ h_product_ge_one hc
    rw [pow_one] at this
    exact this.trans term_rcuemq
  have h_card_le_sc : 10 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    have eval_sum_result := sieve_card_bound.2.2.2
    rcases le_or_gt w.supported_by_K_only 10 with h | h
    · nlinarith
    · have h2 : w.supported_by_K_only ^ 2 ≤ w.supported_by_K_only ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have t_le_tau_times_lo : sc.T ≤ sc.τ * sc.lo := by
    nlinarith [mul_le_mul_of_nonneg_left h_beta_t_le_lo g_nonzero_tau.le, mul_le_mul_of_nonneg_right h_tau_fixed_2 (by linarith : (0 : ℝ) ≤ sc.T)]
  have h_lo_le_one : 1 ≤ sc.lo := by linarith
  have h_sum_bound_3 : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (sieve_parameter_context.depth sc m).n : ℕ) : ℝ) / q' ≤
      sc.τ / 10 ∧ (P : ℕ) ^ (sieve_parameter_context.depth sc m).n ≤ q' := by
    intro P hP
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have hY : 0 ≤ sc.Y := le_trans (Nat.cast_nonneg _) h_diag
    have eval_option_bound : 0 ≤ sc.Y ^ m := pow_nonneg hY m
    have p_eq_maximal_ideal : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag m
    have q_ne_zero_6 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.τ * q' := by
      nlinarith [mul_le_mul_of_nonneg_left hq'.1 g_nonzero_tau.le, mul_le_mul_of_nonneg_left t_le_tau_times_lo eval_option_bound,
        mul_le_mul_of_nonneg_left h_card_le_sc eval_option_bound]
    have h2 : sc.Y ^ m ≤ q' := by nlinarith [mul_le_mul_of_nonneg_left h_lo_le_one eval_option_bound, hq'.1]
    rw [hn]
    push_cast
    constructor
    · rw [div_le_iff₀ q_ne_zero_6]
      nlinarith [mul_le_mul_of_nonneg_left p_eq_maximal_ideal (by linarith : (0 : ℝ) ≤ Fintype.card w.D)]
    · exact_mod_cast p_eq_maximal_ideal.trans h2
  have h_q_3 : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 8 := by
    rw [div_le_iff₀ zero_character_bounded_denominator]; linarith
  have hx := R.h_main_bound_8 m S (fun _ => q) set_mapped_x (fun _ => (1 : ℝ≥0)) h_tower_bound_2 hS (fun _ => hq) h_proper_action_14 (fun _ => le_rfl)
  have hx' := R.h_main_bound_8 (ν := Unit) m (fun _ => ∑ k, S k) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => hsum) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have hx0 := R.h_main_bound_8 (ν := Unit) m (fun _ => (0 : bounded_measurable_function L)) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => valuation_subring_integral) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have h_exists_3 : ∀ y : w.W.M.F, (span_of_finset_pairwise (Finset.univ : Finset Unit) fun _ => y) = y := fun y => by simp [span_of_finset_pairwise]
  simp only [one_smul] at hx hx' hx0
  rw [h_exists_3] at hx' hx0
  rw [R.zero] at hx0
  have hypothesis_name_2 : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n))
      (ε : ℝ) (V : Unit → product_finite_type → 𝓞 L), w.evasion_condition_field_sieve_construction_2 P (sieve_parameter_context.depth sc m).n ε E' V → uniform_random_variable (fun o i => E' i o) :=
    fun P E' ε V h => by convert h.1 using 2
  have hz : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n)),
      uniform_random_variable (fun o i => E' i o) → ∀ i, w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n 0 (E' i) = 0 := fun P E' h_k_exists_2 i =>
    additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift.galois_approximation_and_cone_norm.base_case_and_polynomial_bound.at_zero_is_zero_base_case_and_polynomial_bound w.omega_is_good P _ (((indep_pi_iff (E := E')).1 h_k_exists_2).1 i)
  have h_card_le_one_bound : Fintype.card κ ≤ 1 → ∀ P ∈ sc.ω.S, ∀ [NeZero ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n)], ∃
      (E' : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n)),
      w.evasion_condition_field_sieve_construction_2 P (sieve_parameter_context.depth sc m).n sc.τ E' (fun _ => w.twisted_module_map 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o) ∧
      uniform_random_variable (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.sieve_map_definition P (sieve_parameter_context.depth sc m).n (i.2 • lift_vec_to_O (w.basis_poly_term 1) (w.elementary_row_map 1 (set_mapped_x i.1) (fun o' => -w.twisted_module_map 1 X o') o))) ∧
      w.evasion_condition_field_sieve_construction_2 P (sieve_parameter_context.depth sc m).n sc.τ
        (fun i o => E' ((), i.2) o + w.sieve_map_definition P (sieve_parameter_context.depth sc m).n
          (i.2 • lift_vec_to_O (w.basis_poly_term 1) (w.elementary_row_map 1 (set_mapped_x i.1) (fun o' => -w.twisted_module_map 1 X o') o)))
        (fun k => w.twisted_module_map 1 (set_mapped_x k)) := by
    intro h1 P hP _
    have hSp : P ∈ w.multiplicative_submultiplicative := opaque_X_property_from_group_data hP
    obtain ⟨he1, h_pow_bound_8⟩ := h_sum_bound_3 P hP
    obtain ⟨E', exceptional_set_density, h_embedding_exists, left_kernel_of_one_minus_eps, span_eps_eq_span_h⟩ :=
      zmod_decomposition_bound.exists_error_correction w hSp (n := (sieve_parameter_context.depth sc m).n) (Or.inr h1) h_pow_bound_8 X set_mapped_x hU
    exact ⟨E', ⟨exceptional_set_density.1, fun α τ' => (exceptional_set_density.2 α τ').trans (by linarith)⟩, h_embedding_exists, left_kernel_of_one_minus_eps,
      ⟨span_eps_eq_span_h.1, fun α τ' => (span_eps_eq_span_h.2 α τ').trans (by linarith)⟩⟩
  have hN : norm_from_origin (span_of_finset_pairwise Finset.univ fun k => R.sieve_map_definition (S k) q (set_mapped_x k)) ≤ Fintype.card κ * (sc.T / 2) := by
    refine (additive_combinatorics_sieve.Field.field_galois_approximation.norm_triangle_and_sieve_bound.subadditivity_of_weight w _ _).trans ?_
    have h1 : ∀ k, norm_from_origin (R.sieve_map_definition (S k) q (set_mapped_x k)) ≤ sc.T / 2 := fun k => by
      have h2 := R.norm_sq_bound_single hc norm_inv_two_complex_le_one (hS k) hq (h_proper_action_14 k)
      have h3 : 0 ≤ norm_from_origin (R.sieve_map_definition (S k) q (set_mapped_x k)) := dist_nonneg
      nlinarith
    calc ∑ k ∈ Finset.univ, norm_from_origin (R.sieve_map_definition (S k) q (set_mapped_x k)) ≤ ∑ _k ∈ (Finset.univ : Finset κ), sc.T / 2 :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = Fintype.card κ * (sc.T / 2) := by simp
  have valuation_bound_submodule_2 : norm_from_origin (0 : w.W.M.F) ≤ Fintype.card κ * (sc.T / 2) := by
    rw [norm_from_origin, dist_self]; positivity
  have h_pos_ratio : 0 ≤ sc.e * sc.T ^ 3 := by positivity
  have e_t2_le_e_t3 : sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) h_ramification_tower]
  refine ⟨hAU, ?_, ?_⟩
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [span_of_finset_pairwise, R.zero]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : dist ((span_of_finset_pairwise Finset.univ fun k => R.sieve_map_definition (S k) q (set_mapped_x k)) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o))
            (R.sieve_map_definition (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 2 := by
            refine distance_bound_via_reduction h_case opaque_X_property_from_group_data hx hx' h_loc_condition h_loc_condition h_log_height_bound_2 h_log_height_bound_2 le_rfl le_rfl ?_
            intro P hP
            have hSp : P ∈ w.multiplicative_submultiplicative := opaque_X_property_from_group_data hP
            haveI : NeZero ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', exceptional_set_density, h_embedding_exists, left_kernel_of_one_minus_eps, span_eps_eq_span_h⟩ := h_card_le_one_bound h1 P hP
            refine ⟨_, E', span_eps_eq_span_h, exceptional_set_density, ?_⟩
            have hc' := convolution_independence_reindexing.dist_low_eq_up w   hSp (fun i => S i.1 i.2) h_gamma_bound_3 hle h_sigma_prop_3 (fun k l _ exists_compatible_beta => absurd (Fintype.card_le_one_iff.1 h1 k l) exists_compatible_beta) h_free_eval E' (hypothesis_name_2 P E' _ _ exceptional_set_density)
              h_embedding_exists (fun i a => w.sieve_map_definition P (sieve_parameter_context.depth sc m).n (i.2 • lift_vec_to_O (w.basis_poly_term 1) (a i.1))) left_kernel_of_one_minus_eps
            simp only [one_smul, Finset.sum_apply]
            exact (dist_eq_zero.2 hc').le
        simp only [one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        calc _ ≤ 0 + sc.e * sc.T ^ 2 := key
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk h_ramification_tower]
    · have key : dist ((span_of_finset_pairwise Finset.univ fun k => R.sieve_map_definition (S k) q (set_mapped_x k)) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o))
            (R.sieve_map_definition (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := by
          refine distance_bound_via_reduction h_case opaque_X_property_from_group_data hx hx' h_loc_condition h_loc_condition h_log_height_bound_2 h_log_height_bound_2 le_rfl le_rfl ?_
          intro P hP
          obtain ⟨E, E', hE, h_k_exists_2, hd, -⟩ :=
            main_approximation_construction.sieve_decomposition_main S hc hS hsum hdisj height_zero_one_bound_2 hcard h2 hq hq' h_eq_q X set_mapped_x hU P hP
          refine ⟨E, E', hE, h_k_exists_2, ?_⟩
          simp only [one_smul]
          exact hd
      simp only [one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := key
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk h_ramification_tower]
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [span_of_finset_pairwise]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : 0 - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ inner_product_form ((span_of_finset_pairwise Finset.univ fun k => R.sieve_map_definition (S k) q (set_mapped_x k)) ⊞₂ (0 : ℝ≥0) • kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) ∧
            inner_product_form ((span_of_finset_pairwise Finset.univ fun k => R.sieve_map_definition (S k) q (set_mapped_x k)) ⊞₂ (0 : ℝ≥0) • kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
            refine pairing_bound_via_reduction h_case opaque_X_property_from_group_data hx hx0 h_loc_condition h_loc_condition h_log_height_bound_2 h_log_height_bound_2 zero_le_one le_rfl hN valuation_bound_submodule_2 ?_
            intro P hP
            have hSp : P ∈ w.multiplicative_submultiplicative := opaque_X_property_from_group_data hP
            haveI : NeZero ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', exceptional_set_density, h_embedding_exists, left_kernel_of_one_minus_eps, span_eps_eq_span_h⟩ := h_card_le_one_bound h1 P hP
            refine ⟨_, E', span_eps_eq_span_h, exceptional_set_density, ?_⟩
            have hc' := convolution_independence_reindexing.vanishing_of_convolution_over_number_field     w hSp (fun i => S i.1 i.2) h_gamma_bound_3 hle h_sigma_prop_3 (fun k l _ exists_compatible_beta => absurd (Fintype.card_le_one_iff.1 h1 k l) exists_compatible_beta) h_free_eval E'
              (hypothesis_name_2 P E' _ _ exceptional_set_density) h_embedding_exists (fun i a => w.sieve_map_definition P (sieve_parameter_context.depth sc m).n (i.2 • lift_vec_to_O (w.basis_poly_term 1) (a i.1))) left_kernel_of_one_minus_eps
            simp only [Pi.zero_apply, hz P E' (hypothesis_name_2 P E' _ _ exceptional_set_density), additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift.galois_approximation_and_cone_norm.base_case_and_polynomial_bound.sum_of_zero_is_zero_additive_combinatorics_sieve,
              normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right, normed_smul_metric_space.midpoint_zero_left, one_smul]
            erw [normed_smul_metric_space.op_zero_right, normed_smul_metric_space.midpoint_zero_left]
            exact ⟨hc'.ge, hc'.le⟩
        simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right, normed_smul_metric_space.midpoint_zero_left, one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        have hfin : Fintype.card κ * (sc.T / 2) + 1 ≤ sc.T * Fintype.card κ := by nlinarith
        calc _ ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
          _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin h_pos_ratio]
          _ = _ := by ring
    · have key : -(sc.e * sc.T ^ 2) - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ inner_product_form ((span_of_finset_pairwise Finset.univ fun k => R.sieve_map_definition (S k) q (set_mapped_x k)) ⊞₂ (0 : ℝ≥0) • kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) ∧
            inner_product_form ((span_of_finset_pairwise Finset.univ fun k => R.sieve_map_definition (S k) q (set_mapped_x k)) ⊞₂ (0 : ℝ≥0) • kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
          refine pairing_bound_via_reduction h_case opaque_X_property_from_group_data hx hx0 h_loc_condition h_loc_condition h_log_height_bound_2 h_log_height_bound_2 zero_le_one le_rfl hN valuation_bound_submodule_2 ?_
          intro P hP
          obtain ⟨E, E', hE, h_k_exists_2, -, hip⟩ :=
            main_approximation_construction.sieve_decomposition_main S hc hS hsum hdisj height_zero_one_bound_2 hcard h2 hq hq' h_eq_q X set_mapped_x hU P hP
          refine ⟨E, E', hE, h_k_exists_2, ?_⟩
          simp only [Pi.zero_apply, hz P E' (hypothesis_name_2 P E' _ _ h_k_exists_2), additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift.galois_approximation_and_cone_norm.base_case_and_polynomial_bound.sum_of_zero_is_zero_additive_combinatorics_sieve,
            normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right, normed_smul_metric_space.midpoint_zero_left, one_smul]
          erw [normed_smul_metric_space.op_zero_right, normed_smul_metric_space.midpoint_zero_left]
          exact abs_le.1 hip
      simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right, normed_smul_metric_space.midpoint_zero_left, one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      have hfin : Fintype.card κ * (sc.T / 2) + 2 ≤ sc.T * Fintype.card κ := by nlinarith
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
        _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin h_pos_ratio]
        _ = _ := by ring

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation
