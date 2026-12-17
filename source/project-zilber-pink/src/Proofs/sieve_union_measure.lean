import Proofs.witt_vector_frobenius_4
import Proofs.energy_gap_measure_concentration
import Proofs.tower_norm_interpolation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space probabilistic_independence_bounds

private def sub_fin_succ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {n : ℕ} {η l : ℝ}
    (T : algebraic_cocycle_data D n η l) (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) : flat_sequence W n l η where
  G := T.G
  q := T.q
  f := T.f
  G_at_zero_vanishes E _ := T.G_at_zero_vanishes E
  G_satisfies_property := T.G_satisfies_property
  h_le_refl j hj := T.G_monotone_in_A j j le_rfl hj
  g_negation_symmetry j hj E hE := by simpa using T.g_invariant_under_unit_scaling j hj (-1) E hE
  cocycle_well_defined j hj E E' _ _ := T.cocycle_well_defined j hj E E'
  G_monotone_in_A := T.g_bounded_by_scaled_W
  norm_moment_bound j hj E hE := ⟨(T.inner_product_top_with_g_formula j hj E hE).2, canonical_submodule_pair.tower_element_norm_property T (by linarith [h.prime_bound_3]) hj hE⟩
  interpolation_properties j hj α hα := by
    simpa only [canonical_submodule_pair.distance_scaling_convolution_shift_and_tower_norm_bounds _ _ hα.1] using (T.interpolation_properties j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  tower_eval_le_scaled j hj α hα := by
    simpa only [canonical_submodule_pair.distance_scaling_convolution_shift_and_tower_norm_bounds _ _ hα.1] using (T.interpolation_properties j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  interpolation_bound_convolution_shift_and_tower_norm_bounds _ hj _ hα _ hE := canonical_submodule_pair.interpolation_bound_convolution_shift_and_tower_norm_bounds T hj h hα hE
  h_eqv_measurable := T.h_eqv_measurable
  Q_leq_hom_subgroup := T.Q_leq_hom_subgroup
  cocycle_norm_bound := T.cocycle_norm_bound
  transform_G_has_property := T.transform_G_has_property
  f_eval_valuation_le_one := T.gauss_sum_le_W_bound
  norm_sq_eq_log_p := T.norm_sq_eq_log_p
  moment_bound j hj E₁ E₂ hE := (T.lift_pair_integrality j hj 1 le_rfl E₁ E₂ hE).2.2.2
  p_div_congruence j hj _ _ _ _ hE hs := canonical_submodule_pair.convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.convolution_shift_compat_mod_p_congruence (y := divisibility_structure.mul (eigendecomposition_data η l) (T.G j)) (T.cocycle_action j hj) hE hs
  prime_ge7_tower_bound _ hj _ hr _ _ hE := canonical_submodule_pair.prime_ge7_tower_bound T hj hE h.prime_bound_3 hr
  h_nonpositive_field j hj ρ hρ E hE := ⟨(T.scaled_lift_distance_bound j hj ρ hρ).1.valid_implies_well_formed E hE, (T.scaled_lift_distance_bound j hj ρ hρ).2 E hE⟩
  prob_indep_bound_4 j hj ϱ h_kernel_cond E E' hE := by
    have line : probabilistic_independence_bounds.height_inv_real_le_two E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [probabilistic_independence_bounds.height_inv_real_le_two, Int.cast_natCast]
    exact line ▸ T.cocycle_shift_bound j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_kernel_cond) E E' hE
  exponential_bound_lemma_convolution_shift_and_tower_norm_bounds _ hj _ _ s _ _ _ hk hc hα hα₁ hE := canonical_submodule_pair.exponential_bound_lemma_convolution_shift_and_tower_norm_bounds T hj hE hk hc h hα hα₁ s
  scaled_tower_distance_bound _ hj _ _ s _ _ hk hc hE := canonical_submodule_pair.scaled_tower_distance_bound T hj hE hk hc s



section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def union_of_intervals (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, holds_for_small_eta η l

private theorem union_of_sets_is_open : IsOpen (union_of_intervals η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem union_of_sets_subset_ball (hI : ∀ l ∈ Λ, holds_for_small_eta η l ⊆ support_interval p) : union_of_intervals η Λ ⊆ support_interval p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem positive_measure_of_nonempty (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (kernel_nonzero : Λ.Nonempty) : 0 < energy_sum η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) kernel_nonzero
  obtain ⟨-, eta_pos, eta_lt_quarter, choice_q_H_pi_bound, -⟩ := h.par l hl
  have lo_pos_and_le_upper : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have h_lo_lt_hi : lo η l < hi_expand η l := by rw [lo, hi_expand]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem bound_on_union_of_sets (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (kernel_nonzero : Λ.Nonempty) (hI : ∀ l ∈ Λ, holds_for_small_eta η l ⊆ support_interval p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hi_expand η l ≤ lam) : base_change_data p (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) lam where
  pf := integrable_indicator_set union_of_sets_is_open.measurableSet (union_of_sets_subset_ball hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, h_witness_36, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l h_witness_36))
  pos := (union_bound_energy_and_sum h hl).1 ▸ positive_measure_of_nonempty h kernel_nonzero

omit [NeZero p] in
private theorem sieve_diagonal_identity (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hi_expand η l ≤ lam) :
    inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) = energy_sum η Λ ∧ integral_single p (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) = gap_sum η Λ :=
  ⟨(union_bound_energy_and_sum h hl).1, (union_bound_energy_and_sum h hl).2.1⟩

open Classical in
private theorem sieve_distance_squared_bound [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ)
    (L : ∀ l : Λ, iterative_sequence_structure D η l) (𝒥 : combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, proper_analytic_action_data E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, holds_for_small_eta η l ⊆ support_interval p) {lam : ℝ≥0} (ok : base_change_data p (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) lam) (hl : ∀ l ∈ Λ, hi_expand η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : proper_analytic_action_data (fun ω α => E α ω)) :
    dist (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) n E a) (measure_minkowski_constructions.scaled_indicator 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * log_ratio_expr η)) := by
  obtain ⟨-, -, Z_satisfies_relation⟩ := union_bound_energy_and_sum h hl
  have link : ∀ (l : Λ) (j : Fin n) E, proper_analytic_action_data E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (interval_indicator_probabilistic_independence_bounds_3 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (lift_reduction_interpolation.zmod_reduction_preserves_property j.2 hE)).symm
  have steps : polynomial_function_family p (∑ l ∈ Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) := polynomial_function_family.height_sum_le_bounded_arithmetic_instances_3 fun l hl => (property_of_transformed_function (hI l hl)).smul _
  rw [S.comb_equals hI 𝒥 link hE a]
  exact (S.distance_bound_weighted_sum_generators ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left Z_satisfies_relation (by positivity))

end Windows

open Classical in
theorem main_result_placeholder_algebraic_number_theory_minkowski_2 : main_implication_algebraic_number_theory_minkowski := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := core_nonempty_probabilistic_independence_bounds_3 (exists_nontrivial_element_zmod_p p) W
  obtain ⟨D⟩ := dirichlet_data_nonempty (W := c.W')
  obtain ⟨S⟩ := zeta_measure_existence D hp
  have h : ∀ l ∈ Λ, probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, iterative_sequence_structure D η l := fun l => (nonempty_lift_structure (h l l.2)).some
  choose T hT using fun l : Λ => lift_truncated_sequence (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := jacket_combinatorial_existence h hd T hp ⟨h0, h4⟩
  obtain ⟨h_j_2, hK', e'⟩ := c.lift_junction_with 𝒥 hK
  have hw : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ := ⟨h, hd⟩
  refine ⟨h_j_2, ⟨hK', fun kernel_nonzero hI lam is_homogeneous_2 => ?_⟩, fun l => ⟨⟨c.W', c.φ, c.theta_log_map Unit, c.g, c.F, sub_fin_succ (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.core_morphism_map (e l j E hE))⟩⟩
  have ok := bound_on_union_of_sets hw kernel_nonzero hI is_homogeneous_2
  obtain ⟨ξ, hξ⟩ := sc p W c D S (union_of_intervals η Λ) lam m union_of_sets_is_open (union_of_sets_subset_ball hI) ok
  obtain ⟨entropy_bound_function, sum_lo_times⟩ := sieve_diagonal_identity hw is_homogeneous_2
  have zeta := S.property_row_ops_weighted_comb (n := m + 1) ok.pf ok.le
  rw [entropy_bound_function, sum_lo_times] at zeta
  rw [entropy_bound_function] at hξ
  refine ⟨restrict_coeval c (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) (m + 1)), ξ, lifted_weighted_structure_preserves_bound c zeta, hξ, fun E a hE => ?_⟩
  have scaled_indicator : measure_minkowski_constructions.scaled_indicator h_j_2 E a = c.core_morphism_map (measure_minkowski_constructions.scaled_indicator 𝒥 E a) := e' _ _
  rw [scaled_indicator]
  exact (congrArg (· ^ 2) (c.core_map_is_isometry.dist_eq _ _)).trans_le
    (sieve_distance_squared_bound S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok is_homogeneous_2 E a hE)

end bounded_height_framework.algebraic_number_theory_minkowski
