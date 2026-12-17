module

public import Proofs.lattice_encoding_bounds
public import Proofs.filtered_coefficients
public import Proofs.sieve_construction_estimates
public import Proofs.power_bound_existence
public import Proofs.sieve_equidistribution_estimate
public import Proofs.filter_construction_orthogonality
public import Proofs.approximation_construction
public import Proofs.crt_foldr_sum_identity
public import Proofs.tower_map_additivity
public import Proofs.approximation_transfer_2
public import Proofs.predicate_monotonicity
public import Proofs.integral_operator_bounds
public import Proofs.good_exponent_existence
public import Proofs.parametric_bounds_inequality

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure spectral_character_approximation.sieve_construction_estimates

section Helpers

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem approximate_transitivity {Γ : Type} [Fintype Γ] {y y' y'' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e)
    (h' : corner_distance_structure y' y'' e') : corner_distance_structure y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem distance_monotone {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e) (he : e ≤ e') :
    corner_distance_structure y y' e' := fun X hX => (h X hX).trans he

private theorem distance_symmetric_main_approximation_error_bound {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} {e : ℝ} (h : corner_distance_structure y y' e) : corner_distance_structure y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

private theorem membership_index_uniqueness {g : Parameters} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.pairing_map i) (h' : μ ∈ g.pairing_map i') : i = i' := by
  unfold Parameters.pairing_map at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h_coeff_eq_5, h2'⟩ := h'
  by_contra kernel_nonzero_2
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ g.beta_pos_x.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.h_eta_pos_4.le
    exact_mod_cast Nat.succ_le_of_lt hab
  rcases Nat.lt_or_gt_of_ne kernel_nonzero_2 with hlt | hlt
  · linarith [key i i' hlt]
  · linarith [key i' i hlt]

private theorem coefficient_bounded_by_one_weighted_indicator_approximation (g : Parameters) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : normalization_structure.weighted_indicator_sum_sieve_approximation_2 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.pairing_map i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    unfold normalization_structure.weighted_indicator_sum_sieve_approximation_2
    rw [Finset.sum_eq_single i₀]
    · split_ifs <;> simp [hμ]
    · intro i _ kernel_nonzero_2
      have hn : μ ∉ g.pairing_map i := fun h => kernel_nonzero_2 (membership_index_uniqueness h hμ)
      split_ifs <;> simp [hn]
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at h
    unfold normalization_structure.weighted_indicator_sum_sieve_approximation_2
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    intro i hi
    have hn := h i (Finset.mem_range.mp hi)
    split_ifs <;> simp [hn]

private theorem bounded_function_satisfies_property (g : Parameters) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) :
    decreasing_truncated_sequence_prop n (normalization_structure.weighted_indicator_sum_sieve_approximation_2 g f) := by
  refine ⟨fun j => ?_, ⟨1, coefficient_bounded_by_one_weighted_indicator_approximation g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold normalization_structure.weighted_indicator_sum_sieve_approximation_2
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.pairing_map i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold normalization_structure.weighted_indicator_sum_sieve_approximation_2
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold normalization_structure.weighted_indicator_sum_sieve_approximation_2
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private theorem coeq_two_fifths {h : ℝ} (hh : 0 < h) : ((base_height_threshold h : ℝ≥0) : ℝ) = 2 / 5 * h := by
  unfold base_height_threshold
  rw [Real.coe_toNNReal _ (by positivity)]

private theorem index_bound_and_interval_containment {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (i₀ uniform_zero_bound i : ℕ)
    (hi : i ∈ filtered_index_finset η i₀ uniform_zero_bound) :
    i < (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).K ∧
      (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).pairing_map i ⊆ Set.Icc (3 * ((base_height_threshold h : ℝ≥0) : ℝ)) (4 * ((base_height_threshold h : ℝ≥0) : ℝ)) := by
  simp only [filtered_index_finset, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hlt, hb⟩ := hi
  unfold sieve_construction_estimates.exp_in_range_condition at hb
  obtain ⟨hb1, hb2⟩ := hb
  push_cast at hb1 hb2
  refine ⟨hlt, ?_⟩
  intro μ hμ
  unfold Parameters.pairing_map at hμ
  obtain ⟨h1, h2⟩ := hμ
  have e1 : (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).β * Real.exp (i * (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).η) =
      h * Real.exp (((i : ℝ) - i₀) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp (i * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).β * Real.exp ((i + 1) * (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).η) =
      h * Real.exp (((i : ℝ) - i₀ + 1) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp ((i + 1) * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [e1] at h1
  rw [e2] at h2
  rw [coeq_two_fifths hh]
  have l1 := mul_le_mul_of_nonneg_left hb1 hh.le
  have choice_q_H_pi_bound := mul_le_mul_of_nonneg_left hb2 hh.le
  constructor <;> linarith

private theorem evaluation_at_zero_is_zero_weighted_indicator_approximation (v : spectral_character_approximation.cone_evaluation_bounds.option_int_type) : normalization_structure.optional_nnreal_val 0 v = 0 := by
  cases v <;> simp [normalization_structure.optional_nnreal_val]

private theorem transport_along_functional_equality {sc : sieve_parameter_context} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.field_sieve_data sc Q a) : ∃ J' : w.field_sieve_data sc Q b, J'.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction = J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
  subst hab
  exact ⟨J, rfl⟩

private theorem scaling_commutes_with_reindexing {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Γ' : Type} [Fintype Γ'] (θ : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : uniform_fiber_cardinality f) (F : ∀ α, approximation_data_field_sieve_construction w (Γ α)) :
    corner_distance_structure (scale_tower θ (preimage_2 f hf (approximation_data_field_sieve_construction.iInf_mem_x F))) (preimage_2 f hf (approximation_data_field_sieve_construction.iInf_mem_x fun α => scale_tower θ (F α))) 0 := by
  intro X hX
  have hU := composition_preserves_property_predicate_height_bounds hf X hX
  have key := product_distribution_commutes θ F (fun o => f (X o)) hU
  show dist ((scale_tower θ (approximation_data_field_sieve_construction.iInf_mem_x F)).Y fun o => f (X o)) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => scale_tower θ (F α)).Y fun o => f (X o)) ≤ 0
  rw [key, dist_self]

private theorem smul_commutes_with_product_reindexing {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (c : ℝ≥0) (F : ∀ α : Φ × Fin (r + 1), approximation_data_field_sieve_construction w (ZMod (q α))) :
    corner_distance_structure (preimage_2 (sieve_equidistribution.zmod_product_reindex q) (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex q))
        (approximation_data_field_sieve_construction.iInf_mem_x fun φ => approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x fun β : Unit × Fin (r + 1) => F (φ, β.2))))
      (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x F)) 0 := by
  intro X hX
  have h0 := (corner_distance_structure.smul c (normalization_structure.approximation_algebraic_identities.chinese_remainder_product_identity F)) X hX
  rw [mul_zero] at h0
  rw [dist_comm]
  refine le_of_eq_of_le ?_ h0
  congr 1
  exact (zmod_equidistribution_main.scalar_sum_integral_bounds.scalar_mul_sum_commutes _ _ c).symm

end Helpers

theorem main_approximation_bound_weighted_indicator_approximation (hH : additive_combinatorics_sieve.uniform_nonempty_property) (hT : main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ A : ℝ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    ∀ hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R,
    ∀ i₀ : ℕ, ⌈C * Real.log Θ / η⌉₊ ≤ i₀ → (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ J₀ : Fin κ → w.field_sieve_data sc q (normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound)
      fun i => if i ∈ filtered_index_finset η i₀ uniform_zero_bound then m else 0),
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (2 ^ e) ((masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η),
      corner_distance_structure (scale_tower (5 * m : ℝ≥0) (scaled_combination_filter (base_height_threshold h) (κ * ⌈(base_height_threshold h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          sieve_equidistribution.indicator_map (fun _ : is_norm_on_R2 κ m => 2 ^ e) v 0 (sieve_equidistribution.scaled_zmod_module (Q := fun _ : is_norm_on_R2 κ m => q) 0 fun α => J₀ α.1)))
        (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (is_norm_on_R2 κ m))) := by
  obtain ⟨c₀, exists_orthogonal_nilpotent_element⟩ := normalization_structure.main_existence_variant_subset hT hH
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨galois_orbit_finiteness_2, cf, hM⟩ := exists_orthogonal_nilpotent_element ce hce (⌈A⌉₊ + 1)
  refine ⟨galois_orbit_finiteness_2, fun C hC => ?_⟩
  obtain ⟨c', main_theorem_assembly_3⟩ := sieve_construction_estimates.sieve_construction_main c₀ (max C cf)
  refine ⟨max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))), ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS i₀ hi₀ hi₀' e q _ he1 e2_intertwining hq hlq J₀ J
  have h_sum_bound_20 : c' ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) := le_max_left _ _
  have h_cf_bound : cf ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : 3000 ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hermitian_matrix_eq : 729 * (⌈A⌉₊ + 2) ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.hundred_le_Theta
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have log_bound_15 : 0 ≤ Real.log Θ := Real.log_nonneg h_defect_lower_bound
  have h_third_3 : ∀ k : ℕ, k ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) → Θ ^ k ≤ sc.T :=
    fun k hk => (pow_le_pow_right₀ h_defect_lower_bound hk).trans hS.theta_c_le_t
  have hx : 1 ≤ x := by
    have h1 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by have := hS.h_dim_ge_two; omega) hS.transcendental_adjoin_dedekind_finite.n_le_two_en
    have := Nat.lt_ceil.mp h1
    push_cast at this
    linarith
  obtain ⟨from_membership, main_conjunction_third_group_holds, hnm, hq', h_open_condition, h_varpi_le_sc, r_one_le_g_pow7, hCf⟩ := parametric_inequality_bounds.main_parametric_bounds hS hc3 e he1
  haveI : Nonempty (Fin κ) := ⟨⟨0, from_membership⟩⟩
  have h_i0_eta_bound : (i₀ : ℝ) * η ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ + 1 := by
    have : (C : ℝ) * Real.log Θ ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C cf) log_bound_15
    linarith
  obtain ⟨parameter_constraints_main, h_extra_27, h_beta_in_g⟩ := main_theorem_assembly_3 ce B x sc h η Θ hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound
    (main_sieve_estimate.grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx h_sum_bound_20 hS.transcendental_adjoin_dedekind_finite) hce hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle hS.hundred_le_Theta (h_third_3 c' h_sum_bound_20) hS.eta_inv_bound h_i0_eta_bound hS.lattice_param_eq
  have one_le_exp_beta : 1 ≤ (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β := (one_le_pow₀ analytic_approx).trans h_extra_27.2.2.1
  have h_product_ge_one : 1 ≤ (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_sign_zmod2 : integral_section_main cf sc (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound) sc.T := additive_combinatorics_sieve.integral_section_main.property_downward_in_c h_extra_27 analytic_approx (le_max_right _ _)
  have h_decay_bound_7 : ((make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β * sc.T) ^ cf ≤ sc.G := (pow_le_pow_right₀ h_product_ge_one (le_max_right C cf)).trans h_beta_in_g
  have h_pow_le_17 : sc.G ^ cf ≤ sc.ω.Λ := (pow_le_pow_right₀ wronskian_valuation_bounds_2 h_cf_bound).trans hS.transcendental_adjoin_dedekind_finite.sieve_bound_2
  have beta_ne_zero : 0 < (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β := (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).beta_pos_x
  have quot_bound : (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hS.hη.le))
    exact (mul_le_mul_of_nonneg_left this hS.hh.le).trans (mul_one h).le
  have h_log_decay_bound : Real.log ((make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β * sc.T) ≤ Θ :=
    (Real.log_le_log (mul_pos beta_ne_zero (by linarith)) (mul_le_mul_of_nonneg_right quot_bound (by linarith))).trans hS.log_scale_bound
  have eta_le_bound : (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).η ≤ 1 / 10 := by
    show η ≤ 1 / 10
    linarith [hS.eta_bound]
  have ceil_decay_bound : ⌈(galois_orbit_finiteness_2 : ℝ) * Real.log Θ / (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    show (galois_orbit_finiteness_2 : ℝ) * Real.log Θ / η ≤ C * Real.log Θ / η
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) log_bound_15) hS.hη.le
  have hK : i₀ + ⌈Real.log 2 / (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).η⌉₊ ≤ (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).K := by
    show i₀ + ⌈Real.log 2 / η⌉₊ ≤ i₀ + uniform_zero_bound
    rw [hS.lattice_param_eq]
  have h_base_height_eq : ((base_height_threshold h : ℝ≥0) : ℝ) = 2 / 5 * ((make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β * Real.exp (i₀ * (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).η)) := by
    show _ = 2 / 5 * (h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (i₀ * η))
    rw [coeq_two_fifths hS.hh, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have r_le_g_sq : ((⌈(base_height_threshold h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) ≤ sc.G ^ 4 :=
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast from_membership)) r_one_le_g_pow7
  have h_log_two_nonneg : Real.log q + Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have norm_inv_two_rat_le_one : ((2 ^ e : ℕ) : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q := by
    push_cast
    exact hq
  have h_degree_bound_39 : (galois_orbit_finiteness_2 : ℝ) ^ m * sc.Y ^ sc.n * ((make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β * sc.T) ^ cf ≤ ((2 ^ e : ℕ) : ℝ) := by
    push_cast
    exact hCf galois_orbit_finiteness_2 cf (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β hC h_cf_bound beta_ne_zero quot_bound
  have hJt : ∀ α : is_norm_on_R2 κ m, ∃ h_approx_field : w.field_sieve_data sc (2 ^ e) (normalization_structure.weighted_indicator_sum_sieve_approximation_3 (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound) (filtered_index_finset η i₀ uniform_zero_bound) m α.2),
      h_approx_field.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction = (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := fun α =>
    transport_along_functional_equality (base_case_coefficient_identity hS.hh hS.hη hS.eta_bound hS.m_pos i₀ uniform_zero_bound hS.lattice_param_eq α.2) (J α)
  choose J' hJ' using hJt
  have group_convolution_form : ∀ φ : Fin κ, corner_distance_structure (scale_tower (5 * m : ℝ≥0)
      (normalization_structure.construct_from_J m 0 (J₀ φ) (2 ^ e) (base_height_threshold h) ⌈(base_height_threshold h : ℝ) * sc.G ^ 2⌉₊))
      (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β : Unit × Fin (m + 1) => (J (φ, β.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) := by
    intro φ
    have key := hM w sc (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound) parameter_constraints_main h_sign_zmod2 h_decay_bound_7 hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle h_pow_le_17 hS.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height Θ m hS.m_pos hS.m_leq_D_n hS.m_le_theta hS.hundred_le_Theta
      (h_third_3 cf h_cf_bound) hS.h_log_bound_83 h_log_decay_bound eta_le_bound (base_height_threshold h) i₀ ceil_decay_bound hK h_base_height_eq (filtered_index_finset η i₀ uniform_zero_bound) m le_rfl hS.m_leq_D_n
      (fun i hi => index_bound_and_interval_containment hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound i hi) ⌈(base_height_threshold h : ℝ) * sc.G ^ 2⌉₊ (Nat.le_ceil _) r_le_g_sq
      q (2 ^ e) ⟨e, rfl⟩ norm_inv_two_rat_le_one h_log_two_nonneg h_degree_bound_39 (J₀ φ) (fun l => J' (φ, l))
    simpa only [hJ'] using key
  have h_hom_bound := (normalization_structure.main_construction_approximation (w := w) (Φ := Fin κ) (m := m) (k := 0) (q := q) (q' := 2 ^ e)
    (a := fun _ => normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound) fun i => if i ∈ filtered_index_finset η i₀ uniform_zero_bound then m else 0) hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle
    (fun _ => bounded_function_satisfies_property (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound) fun i => by split_ifs <;> [exact hS.m_leq_D_n; exact Nat.zero_le _])
    (fun _ => coefficient_bounded_by_one_weighted_indicator_approximation (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound) _) J₀ (by push_cast; linarith)
    (by simpa [Fintype.card_prod, Fintype.card_fin] using hnm) (by push_cast; linarith [hq]) h_log_two_nonneg
    (by push_cast; exact hq') (ϖ := base_height_threshold h) h_open_condition h_varpi_le_sc (R' := ⌈(base_height_threshold h : ℝ) * sc.G ^ 2⌉₊)
    (R₁ := κ * ⌈(base_height_threshold h : ℝ) * sc.G ^ 2⌉₊) (Nat.le_ceil _) (by simp)).1
  simp only [evaluation_at_zero_is_zero_weighted_indicator_approximation] at h_hom_bound
  have h2 := corner_distance_structure.scale_tower (5 * m : ℝ≥0) h_hom_bound
  have h3 := scaling_commutes_with_reindexing (5 * m : ℝ≥0) (sieve_equidistribution.zmod_product_reindex fun _ : Fin κ × Fin (m + 1) => 2 ^ e)
    (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : Fin κ × Fin (m + 1) => 2 ^ e))
    (fun φ => normalization_structure.construct_from_J m 0 (J₀ φ) (2 ^ e) (base_height_threshold h) ⌈(base_height_threshold h : ℝ) * sc.G ^ 2⌉₊)
  have h4 := corner_distance_structure.preimage_2 (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : Fin κ × Fin (m + 1) => 2 ^ e)) (corner_distance_structure.iInf_mem_x group_convolution_form)
  have h5 := smul_commutes_with_product_reindexing (q := fun _ : Fin κ × Fin (m + 1) => 2 ^ e) (m : ℝ≥0)
    (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
  refine distance_monotone (approximate_transitivity (approximate_transitivity (approximate_transitivity h2 h3) h4) h5) ?_
  show zmod_equidistribution_main.sieve_decay_power sc 6 + 0 + Real.sqrt (∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2) + 0 ≤ _
  have hy0 : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_cast_nonneg_4 _
  have hz : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add h_cast_nonneg_4, Real.rpow_neg_one, div_eq_mul_inv]
  have coeff_bound_4 : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 :=
    div_le_div_of_nonneg_left hy0.le (by norm_num) hS.hundred_le_Theta
  have norm_nonneg_z : 0 ≤ Θ ^ (-A) / Θ := div_nonneg hy0.le h_cast_nonneg_4.le
  have hx1 : Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    apply Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound
    push_cast
    linarith [Nat.le_ceil A]
  have hx0 : 0 ≤ Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) := (Real.rpow_pos_of_pos h_cast_nonneg_4 _).le
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 6 ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    unfold zmod_equidistribution_main.sieve_decay_power
    have ha : (1 / 3 : ℝ) ^ 6 = 1 / 729 := by norm_num
    rw [ha]
    have h_max_bound_3 : (729 : ℝ) * (⌈A⌉₊ + 2) ≤ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) : ℕ) := by
      exact_mod_cast hermitian_matrix_eq
    have theta_pow_pos_2 : 0 < Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) := pow_pos h_cast_nonneg_4 _
    calc sc.T ^ (-(1 / 729 : ℝ)) = (sc.T ^ (1 / 729 : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
      _ ≤ ((Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))))) ^ (1 / 729 : ℝ))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos theta_pow_pos_2 _) (Real.rpow_le_rpow theta_pow_pos_2.le hS.theta_c_le_t (by norm_num))
      _ = Θ ^ (-(((max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) : ℕ) * (1 / 729 : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4.le, Real.rpow_neg h_cast_nonneg_4.le]
      _ ≤ Θ ^ (-(A + 1)) := by
          apply Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound
          have := Nat.le_ceil A
          linarith
  have hsum : ∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 = κ * (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 := by
    simp
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by
    simp [is_norm_on_R2, Fintype.card_prod]
  have hs1 : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr (by exact_mod_cast from_membership)
  have hss : Real.sqrt κ ≤ Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hx0]
  have p1 := mul_le_mul_of_nonneg_left hx1 (Real.sqrt_nonneg (κ : ℝ))
  have p2 : Θ ^ (-A) / Θ ≤ Real.sqrt κ * (Θ ^ (-A) / Θ) := le_mul_of_one_le_left norm_nonneg_z hs1
  have two_pow_le_ack_three := mul_le_mul_of_nonneg_left coeff_bound_4 (Real.sqrt_nonneg (κ : ℝ))
  have pow_four_le_two_pow := mul_le_mul_of_nonneg_left hss hy0.le
  have primrec2_const_second : 0 ≤ Real.sqrt κ * Θ ^ (-A) := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have hecke_Hv_satisfies_condition : Real.sqrt κ * (Θ ^ (-A) / 100) = Real.sqrt κ * Θ ^ (-A) / 100 := by ring
  linarith

end spectral_character_approximation.Base.weighted_indicator_approximation
