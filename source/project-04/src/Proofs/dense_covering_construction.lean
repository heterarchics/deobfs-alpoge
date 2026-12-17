import Proofs.shifted_submodule_measure
import Proofs.convex_comb_norm_bounds

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space probabilistic_independence_bounds

private def is_scalar_tower_map {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {n : ℕ} {η l : ℝ}
    (T : algebraic_cocycle_data D n η l) (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) : dynamical_system_data W n l η where
  G := T.G
  q := T.q
  f := T.f
  S_G_at_zero_is_zero E _ := T.S_G_at_zero_is_zero E
  S_G_is := T.S_G_is
  h_le_refl j hj := T.g_monotone_in_gamma j j le_rfl hj
  g_negation_symmetry j hj E hE := by simpa using T.S_G_unit_scaling_invariant j hj (-1) E hE
  cocycle_well_defined j hj E E' _ _ := T.cocycle_well_defined j hj E E'
  g_monotone_in_gamma := T.g_bounded_by_lambda_W
  norm_moment_bound j hj E hE := ⟨(T.S_G_dense_approximation_value j hj E hE).2, approximation_data_height_comparison_framework.T_G_in_set T (by linarith [h.prime_bound]) hj hE⟩
  lift_interpolation_properties j hj α hα := by
    simpa only [approximation_data_height_comparison_framework.convex_comb_distance_identity _ _ hα.1] using (T.lift_interpolation_properties j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  tower_eval_le_scaled j hj α hα := by
    simpa only [approximation_data_height_comparison_framework.convex_comb_distance_identity _ _ hα.1] using (T.lift_interpolation_properties j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  convex_comb_T_G_bounds _ hj _ hα _ hE := approximation_data_height_comparison_framework.convex_comb_T_G_bounds T hj h hα hE
  h_eqv_measurable := T.h_eqv_measurable
  q_satisfies_indexed_norm_entropy_fiber_3 := T.q_satisfies_indexed_norm_entropy_fiber_3
  cocycle_norm_bound := T.cocycle_norm_bound
  lifted_G_satisfies_condition := T.lifted_G_satisfies_condition
  f_eval_valuation_le_one := T.lifted_G_le_W
  norm_sq_eq_log_p := T.norm_sq_eq_log_p
  moment_bound j hj E₁ E₂ hE := (T.lift_output_integrality j hj 1 le_rfl E₁ E₂ hE).2.2.2
  p_div_congruence j hj _ _ _ _ hE hs := approximation_data_height_comparison_framework.convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.convolution_shift_compat_mod_congruence (y := reduction_structure_residue_map_module_structure.mul (residue_field_of_W η l) (T.G j)) (T.cocycle_action j hj) hE hs
  truncated_statement_p7 _ hj _ hr _ _ hE := approximation_data_height_comparison_framework.truncated_statement_p7 T hj hE h.prime_bound hr
  h_nonpositive_field j hj ρ hρ E hE := ⟨(T.lift_q_distance_bound j hj ρ hρ).1.phi_satisfies_property E hE, (T.lift_q_distance_bound j hj ρ hρ).2 E hE⟩
  prob_indep_bound_4 j hj ϱ h_kernel_cond E E' hE := by
    have line : probabilistic_independence_bounds.span_scaled_element E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [probabilistic_independence_bounds.span_scaled_element, Int.cast_natCast]
    exact line ▸ T.cocycle_shift_bound j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_kernel_cond) E E' hE
  truncated_statement_alpha_bound _ hj _ _ s _ _ _ hk hc hα hα₁ hE := approximation_data_height_comparison_framework.truncated_statement_alpha_bound T hj hE hk hc h hα hα₁ s
  distance_approximation_bound_convolution_shift_and_tower_norm_bounds _ hj _ _ s _ _ hk hc hE := approximation_data_height_comparison_framework.distance_approximation_bound_convolution_shift_and_tower_norm_bounds T hj hE hk hc s


variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
def lifted_structure_exists {l : ℝ} (S : transcendence_data_transcendence_height_bounds_2 W n l η) : Prop :=
  ∃ (D : dense_data_structure S.W) (L : step_finite_decomposition D η l), ∀ j, S.T.G j = (L.G j).up n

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
    (hl : ∀ l ∈ Λ, hi_embedding η l ≤ lam) : valid_encoding_structure_conditional_midpoint_protocol p (norm_tuple (union_of_intervals η Λ)) lam where
  pf := integrable_indicator_set union_of_sets_is_open.measurableSet (union_of_sets_subset_ball hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, h_witness_33, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l h_witness_33))
  pos := (partition_sum_bounds h hl).1 ▸ positive_measure_of_nonempty h kernel_nonzero

open Classical in
private theorem good_covering_exists [W.IsDense] {D : dense_data_structure W} (S : graded_system D) (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ)
    (L : ∀ l : Λ, step_finite_decomposition D η l) (𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    approximation_bound_property_module_map_teichmuller 𝒥 := by
  intro kernel_nonzero hI lam hl
  have ok := bound_on_union_of_sets h kernel_nonzero hI hl
  obtain ⟨sum_lo_sq_times, sum_lo_times, of_target⟩ := partition_sum_bounds h hl
  have zeta := S.weighted_sum_is_homomorphism (n := n) ok.pf ok.le
  have exact := S.exact union_of_sets_is_open (union_of_sets_subset_ball hI) ok n
  rw [union_of_intervals, sum_lo_sq_times] at zeta exact
  rw [sum_lo_times] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (interval_indicator_probabilistic_independence_bounds_2 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (lift_reduction_interpolation.exponential_sum_preserved_under_reduction j.2 hE)).symm
  have steps : approximation_transfer_3 p (∑ l ∈ Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l) := approximation_transfer_3.growth_bound_finset_sum fun l hl => (integrable_charfunc (hI l hl)).smul _
  rw [S.comb_equals_ideal_map_of_weighted_sum hI 𝒥 link hE a]
  exact (S.squared_distance_bound_for_ideal_maps ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left of_target (by positivity))

private theorem core_combinatorial_property_transfer (c : Core W) {𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 c.W' n η Λ} (h : approximation_bound_property_module_map_teichmuller 𝒥) {h_j : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → product_finite_type → ZMod (p ^ n)) a, h_j.comb E a = c.map_2 (𝒥.comb E a)) :
    approximation_bound_property_module_map_teichmuller h_j := by
  intro kernel_nonzero hI lam hl
  obtain ⟨ζ, zeta, exact, of_target⟩ := h kernel_nonzero hI lam hl
  refine ⟨restrict_coeval c ζ, restrict_preserves_module_map_teichmuller_2 c zeta, exact.map_2 c, fun E a hE => ?_⟩
  have pairing_map : measure_minkowski_constructions.pairing_map h_j E a = c.map_2 (measure_minkowski_constructions.pairing_map 𝒥 E a) := e _ _
  rw [pairing_map]
  exact (congrArg (· ^ 2) (c.core_map_is_isometry.dist_eq _ _)).trans_le (of_target E a hE)

open Classical in
theorem existence_dense_combinatorial_family (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_embedding η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ, (𝒥.variance_and_distance_property ∧ approximation_bound_property_module_map_teichmuller 𝒥) ∧ ∀ l : Λ, ∃ S : transcendence_data_transcendence_height_bounds_2 W n l η, lifted_structure_exists S ∧ ∀ (j : Fin n) E, uniform_random_variable E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.map_2 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := core_nonempty_probabilistic_independence_bounds_2 (exists_nontrivial_element_zmod_alg_closure p) W
  obtain ⟨D⟩ := exp_tower_bound (W := c.W')
  obtain ⟨S⟩ := zeta_function_exists D hp
  have h : ∀ l ∈ Λ, probabilistic_independence_bounds.sieve_parameter_conditions p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, step_finite_decomposition D η l := fun l => (sorted_enumeration_exists (h l l.2)).some
  choose T hT using fun l : Λ => dense_truncation_existence (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := jacket_existence_for_large_prime h hd T hp ⟨h0, h4⟩
  obtain ⟨h_j, hK', e'⟩ := c.lift_jungle_with_property 𝒥 hK
  have ex : approximation_bound_property_module_map_teichmuller 𝒥 := good_covering_exists S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨h_j, ⟨hK', core_combinatorial_property_transfer c ex e'⟩, fun l => ⟨⟨c.W', c.φ, c.log_cubed_bound Unit, c.g, c.F, is_scalar_tower_map (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.map_2 (e l j E hE))⟩⟩

end bounded_height_framework.E.lattice_approximation_construction
