import Proofs.witt_vector_frobenius_7
import Proofs.shifted_submodule_measure
import Proofs.convex_comb_norm_bounds

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space probabilistic_independence_bounds

private def sub_fin_succ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {n : ℕ} {η l : ℝ}
    (T : algebraic_cocycle_data D n η l) (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) : tower_data_probabilistic_independence_bounds W n l η where
  G := T.G
  q := T.q
  f := T.f
  S_G_at_zero_is_zero E _ := T.S_G_at_zero_is_zero E
  S_G_is := T.S_G_is
  h_le_refl j hj := T.g_monotone_in_gamma j j le_rfl hj
  g_negation_symmetry j hj E hE := by simpa using T.S_G_unit_scaling_invariant j hj (-1) E hE
  cocycle_well_defined j hj E E' _ _ := T.cocycle_well_defined j hj E E'
  g_monotone_in_gamma := T.g_bounded_by_lambda_W
  norm_moment_bound j hj E hE := ⟨(T.S_G_dense_approximation_value j hj E hE).2, canonical_submodule_pair.T_G_in_set T (by linarith [h.prime_bound]) hj hE⟩
  lift_interpolation_properties j hj α hα := by
    simpa only [canonical_submodule_pair.convex_comb_distance_identity _ _ hα.1] using (T.lift_interpolation_properties j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  tower_eval_le_scaled j hj α hα := by
    simpa only [canonical_submodule_pair.convex_comb_distance_identity _ _ hα.1] using (T.lift_interpolation_properties j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  convex_comb_T_G_bounds _ hj _ hα _ hE := canonical_submodule_pair.convex_comb_T_G_bounds T hj h hα hE
  h_eqv_measurable := T.h_eqv_measurable
  q_satisfies_indexed_norm_entropy_fiber_3 := T.q_satisfies_indexed_norm_entropy_fiber_3
  cocycle_norm_bound := T.cocycle_norm_bound
  lifted_G_satisfies_condition := T.lifted_G_satisfies_condition
  f_eval_valuation_le_one := T.lifted_G_le_W
  norm_sq_eq_log_p := T.norm_sq_eq_log_p
  moment_bound j hj E₁ E₂ hE := (T.lift_output_integrality j hj 1 le_rfl E₁ E₂ hE).2.2.2
  p_div_congruence j hj _ _ _ _ hE hs := canonical_submodule_pair.convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.convolution_shift_compat_mod_congruence (y := modular_function_space.mul (upper_endpoint_nnreal η l) (T.G j)) (T.cocycle_action j hj) hE hs
  truncated_statement_p7 _ hj _ hr _ _ hE := canonical_submodule_pair.truncated_statement_p7 T hj hE h.prime_bound hr
  h_nonpositive_field j hj ρ hρ E hE := ⟨(T.lift_q_distance_bound j hj ρ hρ).1.phi_satisfies_property E hE, (T.lift_q_distance_bound j hj ρ hρ).2 E hE⟩
  prob_indep_bound_4 j hj ϱ h_kernel_cond E E' hE := by
    have line : probabilistic_independence_bounds.span_scaled_element E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [probabilistic_independence_bounds.span_scaled_element, Int.cast_natCast]
    exact line ▸ T.cocycle_shift_bound j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_kernel_cond) E E' hE
  truncated_statement_alpha_bound _ hj _ _ s _ _ _ hk hc hα hα₁ hE := canonical_submodule_pair.truncated_statement_alpha_bound T hj hE hk hc h hα hα₁ s
  distance_approximation_bound_convolution_shift_and_tower_norm_bounds _ hj _ _ s _ _ hk hc hE := canonical_submodule_pair.distance_approximation_bound_convolution_shift_and_tower_norm_bounds T hj hE hk hc s



section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def union_of_intervals (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, shift_join η l

private theorem union_of_sets_is_open : IsOpen (union_of_intervals η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem union_of_sets_subset_ball (hI : ∀ l ∈ Λ, shift_join η l ⊆ support_interval p) : union_of_intervals η Λ ⊆ support_interval p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem positive_measure_of_nonempty (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (kernel_nonzero : Λ.Nonempty) : 0 < energy_sum η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) kernel_nonzero
  obtain ⟨-, eta_pos, eta_lt_quarter, q_times_H1_times_exp_le_H1_pi, -⟩ := h.par l hl
  have lo_positive_row_ops_weighted_comb : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have h_lo_lt_hi : lo η l < hi_embedding η l := by rw [lo, hi_embedding]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem bound_on_union_of_sets (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (kernel_nonzero : Λ.Nonempty) (hI : ∀ l ∈ Λ, shift_join η l ⊆ support_interval p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hi_embedding η l ≤ lam) : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) lam where
  pf := integrable_indicator_set union_of_sets_is_open.measurableSet (union_of_sets_subset_ball hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, h_witness_21, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l h_witness_21))
  pos := (partition_sum_bounds h hl).1 ▸ positive_measure_of_nonempty h kernel_nonzero

omit [NeZero p] in
private theorem sieve_diagonal_identity (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hi_embedding η l ≤ lam) :
    inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) = energy_sum η Λ ∧ integral_single p (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) = gap_sum η Λ :=
  ⟨(partition_sum_bounds h hl).1, (partition_sum_bounds h hl).2.1⟩

open Classical in
private theorem sieve_distance_squared_bound [W.IsDense] {D : dense_data_structure W} (S : zeta_function_structure D) (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ)
    (L : ∀ l : Λ, step_finite_decomposition D η l) (𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, shift_join η l ⊆ support_interval p) {lam : ℝ≥0} (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) lam) (hl : ∀ l ∈ Λ, hi_embedding η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : uniform_random_variable (fun ω α => E α ω)) :
    dist (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) n E a) (measure_minkowski_constructions.pairing_map 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * eval_option_pl_u η)) := by
  obtain ⟨-, -, of_target⟩ := partition_sum_bounds h hl
  have link : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (interval_indicator_probabilistic_independence_bounds_2 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (lift_reduction_interpolation.exponential_sum_preserved_under_reduction j.2 hE)).symm
  have steps : approximation_transfer_3 p (∑ l ∈ Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l) := approximation_transfer_3.eval_finset_sum_valuation_height_bounds_5 fun l hl => (integrable_charfunc (hI l hl)).smul _
  rw [S.comb_equals_ideal_map_of_weighted_sum hI 𝒥 link hE a]
  exact (S.squared_distance_bound_for_ideal_maps ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left of_target (by positivity))

end Windows

open Classical in
theorem main_result_placeholder_algebraic_number_theory_minkowski_2 : main_implication_algebraic_number_theory_minkowski := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := core_nonempty_probabilistic_independence_bounds_2 (exists_nontrivial_element_zmod_alg_closure p) W
  obtain ⟨D⟩ := exp_tower_bound (W := c.W')
  obtain ⟨S⟩ := zeta_function_exists D hp
  have h : ∀ l ∈ Λ, probabilistic_independence_bounds.sieve_parameter_conditions p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, step_finite_decomposition D η l := fun l => (sorted_enumeration_exists (h l l.2)).some
  choose T hT using fun l : Λ => dense_truncation_existence (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := jacket_existence_for_large_prime h hd T hp ⟨h0, h4⟩
  obtain ⟨h_j, hK', e'⟩ := c.lift_jungle_with_property 𝒥 hK
  have hw : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ := ⟨h, hd⟩
  refine ⟨h_j, ⟨hK', fun kernel_nonzero hI lam is_homogeneous_2 => ?_⟩, fun l => ⟨⟨c.W', c.φ, c.log_cubed_bound Unit, c.g, c.F, sub_fin_succ (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.map_2 (e l j E hE))⟩⟩
  have ok := bound_on_union_of_sets hw kernel_nonzero hI is_homogeneous_2
  obtain ⟨ξ, hξ⟩ := sc p W c D S (union_of_intervals η Λ) lam m union_of_sets_is_open (union_of_sets_subset_ball hI) ok
  obtain ⟨sum_lo_sq_times, sum_lo_times⟩ := sieve_diagonal_identity hw is_homogeneous_2
  have zeta := S.weighted_sum_is_homomorphism (n := m + 1) ok.pf ok.le
  rw [sum_lo_sq_times, sum_lo_times] at zeta
  rw [sum_lo_sq_times] at hξ
  refine ⟨restrict_coeval c (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) (m + 1)), ξ, restrict_preserves_module_map_teichmuller_2 c zeta, hξ, fun E a hE => ?_⟩
  have pairing_map : measure_minkowski_constructions.pairing_map h_j E a = c.map_2 (measure_minkowski_constructions.pairing_map 𝒥 E a) := e' _ _
  rw [pairing_map]
  exact (congrArg (· ^ 2) (c.core_map_is_isometry.dist_eq _ _)).trans_le
    (sieve_distance_squared_bound S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok is_homogeneous_2 E a hE)

end bounded_height_framework.algebraic_number_theory_minkowski
