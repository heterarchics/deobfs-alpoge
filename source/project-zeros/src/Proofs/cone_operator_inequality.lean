module

public import Proofs.convolution_shift_approx
public import Proofs.componentwise_independence
public import Proofs.norm_transfer_embedding
public import Proofs.p_adic_convolution_distance
public import Proofs.pair_cone_evaluation_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.cone_operator_inequality

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem operator_identity_away_from_one {p : ℕ} (hW : prime_interval_and_condition_prop) {hi : ℝ} (hhi : hi < p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (μ : ℝ) (hμ : μ ≠ 1) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ μ = γ μ := by
  unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [Set.indicator_apply, h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨lt_of_le_of_ne h1 (Ne.symm hμ), by linarith⟩) γ

theorem operator_support_bounds {p : ℕ} (hW : prime_interval_and_condition_prop) {γ : ℝ → ℝ≥0} {μ : ℝ} (h : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ μ ≠ 0) :
    1 < μ ∧ μ < p := by
  unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps at h
  rw [hW.1 p] at h
  exact (Set.mem_of_indicator_ne_zero h : μ ∈ Set.Ioo (1 : ℝ) p)

theorem ae_ne_one : ∀ᵐ μ : ℝ ∂volume, μ ≠ 1 := by
  simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℝ)) (1 : ℝ))

theorem cone_bilinear_simplification {p : ℕ} [Fact p.Prime] (hW : prime_interval_and_condition_prop) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (hb : ∀ m μ, b m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    additive_combinatorics_sieve.Cone.cross_sum_p_adic p n a b = weighted_integral_sum_additive_combinatorics_sieve n a b := by
  rcases hhi with rfl | hhi
  · simp [additive_combinatorics_sieve.Cone.cross_sum_p_adic, weighted_integral_sum_additive_combinatorics_sieve]
  unfold additive_combinatorics_sieve.Cone.cross_sum_p_adic weighted_integral_sum_additive_combinatorics_sieve
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller
  rw [integral_equals_Ioi_integral (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ae_ne_one] with μ hμ
    rw [operator_identity_away_from_one hW hhi (ha m) μ hμ, operator_identity_away_from_one hW hhi (hb m) μ hμ]
  · have h1 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m) μ ≠ 0 := by
      intro h
      simp [h] at hμ
    exact operator_support_bounds hW h1

theorem cone_linear_simplification {p : ℕ} [Fact p.Prime] (hW : prime_interval_and_condition_prop) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    additive_combinatorics_sieve.Cone.top_val p n a = single_weight_integral_sum n a := by
  rcases hhi with rfl | hhi
  · simp [additive_combinatorics_sieve.Cone.top_val, single_weight_integral_sum]
  unfold additive_combinatorics_sieve.Cone.top_val single_weight_integral_sum
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold entropy_decomposition_determinant.module_map_teichmuller.integral_single
  rw [integral_equals_Ioi_integral (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ae_ne_one] with μ hμ
    rw [operator_identity_away_from_one hW hhi (ha m) μ hμ]
  · exact operator_support_bounds hW (p := p) (γ := a m) (by exact_mod_cast hμ)

theorem constant_function_property_cone_operator_inequality (n : ℕ) (r : ℝ≥0) : decreasing_truncated_sequence_prop n (truncate_at_j n fun _ => r) := by
  refine ⟨fun m => ?_, ⟨r, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold truncate_at_j; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold truncate_at_j; split_ifs
    · exact le_rfl
    · simp
  · unfold truncate_at_j; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold truncate_at_j; simp [show ¬ m < n by omega]

theorem smul_const_eq_const_smul (n : ℕ) (t : ℝ≥0) : (t • truncate_at_j n fun _ => (1 : ℝ≥0)) = truncate_at_j n fun _ => t := by
  funext j μ
  simp only [truncate_at_j, Pi.smul_apply]
  split_ifs <;> simp

open Classical in
theorem main_inequality_bound_cone_operator_inequality (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ]
    [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, decreasing_truncated_sequence_prop sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (intertwining_structured_decomposition_partition_3 : st_monotone_gap_condition e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_lo_bound_2 : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (h_card_bound_8 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n)) (hE : uniform_random_variable fun o α => E α o)
    (N : Finset (OnePoint (ZMod (P : ℕ)))) (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v ∈ N, ∃ exists_derivative_operator : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 exists_derivative_operator ∧
      zc v = σ' • (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ exists_derivative_operator))
    (hzi : ∃ block_index_injection : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 block_index_injection ∧
      zc OnePoint.infty = hi.toNNReal • (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e.lo π)))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ block_index_injection))
    (s : OnePoint (ZMod (P : ℕ))) (hs : s ∉ insert OnePoint.infty N)
    {combined_structural_conditions_analytic_coordinate_subalgebra : ℝ} (h_combined_conditions : ∀ v ∈ insert OnePoint.infty N, norm_from_origin (zc v) ≤ combined_structural_conditions_analytic_coordinate_subalgebra)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi ≤ (P : ℕ))
    (prime_int_p : 8 * √(sc.n : ℝ) * ((N.card + 1) * combined_structural_conditions_analytic_coordinate_subalgebra) ≤ (P : ℕ)) :
    N.card * σ' * sum_st_diagonal sc.n st + hi * sum_lo_plus_inr e sc.n st - 2 * Fintype.card Pl ≤
      inner_product_form (fibonacci_map_zmod_p (P : ℕ) (insert OnePoint.infty N) zc s)
        (span_of_finset_pairwise Finset.univ (Sum.elim
          (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) s)
          (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  have h_lo_le_one : 1 ≤ lo := le_trans (by exact_mod_cast hσ1) h_lo_bound_2
  have h_lo_nonneg_2 : 0 ≤ lo := by linarith
  have h_ratio_nonneg : 0 ≤ hi := by linarith
  have h_coe_to_nnreal_2 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_lo_nonneg_2
  have coe_to_nnreal_eq : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_ratio_nonneg
  have n_zero_or_lt : sc.n = 0 ∨ hi < ((P : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos sc.n with h | h
    · exact Or.inl h
    · right
      have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast h
      have hn2 : (1 : ℝ) ≤ (sc.n : ℝ) ^ 2 := by nlinarith
      have hc3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
      have h5 : (16 : ℝ) * 1 * 5 * hi ≤ 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi := by
        gcongr
        linarith
      linarith
  have h_support_finite_5 : ∀ α j μ, st α j μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi := fun α j μ h =>
    ⟨le_trans h_lo_le_one (hsupp α j μ h).1, (hsupp α j μ h).2⟩
  have fiberwise_indep : ∀ α, uniform_random_variable (E α) := fun α =>
    hE.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have hud : ∀ π, e.up π ≠ e.lo π := fun π h => by
    have h' := e.injective h
    simp at h'
  have h_trunc_error_bound : ∀ π, uniform_random_variable (shifted_pair (E (e.up π)) (E (e.lo π))) := fun π =>
    hE.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.lo π)))
      fun y => ⟨fun α => if α = e.up π then y.1 else y.2, by simp [(hud π).symm]⟩)
  let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →
      (Pl → ZMod ((P : ℕ) ^ sc.n)) × (Pl → ZMod ((P : ℕ) ^ sc.n)) × (h_pl_type → ZMod ((P : ℕ) ^ sc.n)) :=
    fun x => (fun π => x (e.up π), fun π => x (e.lo π), fun i => x (e (Sum.inr i)))
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      simp only [f, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | j
      · fin_cases i
        · exact congrFun h1 π
        · exact congrFun h2 π
      · exact congrFun h3 j
    · rintro ⟨A, B, C⟩
      refine ⟨fun α => match e.symm α with
        | Sum.inl (π, i) => if i = 0 then A π else B π
        | Sum.inr j => C j, ?_⟩
      simp [f, root_continuity_and_factorization.up, root_continuity_and_factorization.lo]
  have lie_adj_intertwining : uniform_random_variable fun o =>
      ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (equiv_is_valid (Equiv.ofBijective f hfb))
  have hz' : ∀ v ∈ N, ∃ exists_derivative_operator : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 exists_derivative_operator ∧
      zc v = span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) sc.n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ exists_derivative_operator := by
    intro v boolean_component_weight
    obtain ⟨exists_derivative_operator, ⟨I, hI⟩, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩ := hz v boolean_component_weight
    refine ⟨σ' • exists_derivative_operator, ⟨I, iterated_step.scalar_mul_preserves_vanishing hI σ'⟩, ?_⟩
    rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral, smul_dist_add, entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes]
    congr 2
    funext x
    rcases x with π | i
    · exact (step_function_structure_matrix_step_filtration_foundations.cone_map_smul (w.sys P h_card_bound_8) (hst _) (hst _) σ' (h_trunc_error_bound π) v).symm
    · exact (cone_construction_smul (w.sys P h_card_bound_8) (hst _) σ' (fiberwise_indep _)).symm
  have h_mem_span : ∃ block_index_injection : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 block_index_injection ∧
      zc OnePoint.infty = span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => hi.toNNReal) (E (e.lo π)))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => hi.toNNReal) (E (e (Sum.inr i))))) ⊞₂ block_index_injection := by
    obtain ⟨block_index_injection, ⟨I, hI⟩, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩ := hzi
    refine ⟨hi.toNNReal • block_index_injection, ⟨I, iterated_step.scalar_mul_preserves_vanishing hI _⟩, ?_⟩
    rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral, smul_dist_add, entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes]
    congr 2
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← cone_construction_smul (w.sys P h_card_bound_8) (constant_function_property_cone_operator_inequality sc.n 1) _ (fiberwise_indep _), smul_const_eq_const_smul]
    · simp only [Sum.elim_inr]
      rw [← cone_construction_smul (w.sys P h_card_bound_8) (constant_function_property_cone_operator_inequality sc.n 1) _ (fiberwise_indep _), smul_const_eq_const_smul]
  have h_total_degree : 8 * √(sc.n : ℝ) * norm_from_origin (fibonacci_map_zmod_p (P : ℕ) (insert OnePoint.infty N) zc s) ≤ (P : ℕ) := by
    have h1 := norm_transfer_and_onepoint_embedding.norm_subadditivity_norm_transfer_and_onepoint_embedding (insert OnePoint.infty N) zc s
    have h2 : ∑ v ∈ insert OnePoint.infty N, norm_from_origin (zc v) ≤ (N.card + 1) * combined_structural_conditions_analytic_coordinate_subalgebra := by
      have h := Finset.sum_le_card_nsmul (insert OnePoint.infty N) (fun v => norm_from_origin (zc v)) combined_structural_conditions_analytic_coordinate_subalgebra h_combined_conditions
      rw [Finset.card_insert_of_notMem infty_not_in_good_set, nsmul_eq_mul] at h
      exact_mod_cast h
    have h3 : 0 ≤ 8 * √(sc.n : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) h3).trans prime_int_p
  have key := sieve_weighted_sum_bounds_2.main_inequality_componentwise_independence_bounds (w.sys P h_card_bound_8) w.rational_linear_map_integrality (n := sc.n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(intertwining_structured_decomposition_partition_3 π m μ).1, (intertwining_structured_decomposition_partition_3 π m μ).2.1⟩) (fun π m μ => (intertwining_structured_decomposition_partition_3 π m μ).2.2.1)
    (fun i m μ => hle _ m μ)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, h_coe_to_nnreal_2]; simpa using h_lo_le_one)
    (Real.toNNReal_le_toNNReal hlh) (by rw [h_coe_to_nnreal_2, coe_to_nnreal_eq]; exact hhi)
    (fun π m μ h => by rw [h_coe_to_nnreal_2, coe_to_nnreal_eq]; exact hsupp _ m μ h)
    (fun i m μ h => by rw [h_coe_to_nnreal_2, coe_to_nnreal_eq]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) lie_adj_intertwining N infty_not_in_good_set hk
    (σ := σ') (by rw [← NNReal.coe_le_coe, h_coe_to_nnreal_2]; exact h_lo_bound_2) (by rw [coe_to_nnreal_eq]; exact hp) zc
    hz' h_mem_span s hs h_total_degree
  have hg : ∀ α, cross_sum_p_adic (P : ℕ) sc.n (st α) (st α) = weighted_integral_sum_additive_combinatorics_sieve sc.n (st α) (st α) :=
    fun α => cone_bilinear_simplification w.rational_linear_map_integrality n_zero_or_lt (h_support_finite_5 α) (h_support_finite_5 α)
  have hm : ∀ α, additive_combinatorics_sieve.Cone.top_val (P : ℕ) sc.n (st α) = single_weight_integral_sum sc.n (st α) :=
    fun α => cone_linear_simplification w.rational_linear_map_integrality n_zero_or_lt (h_support_finite_5 α)
  have gram_det_result : ∑ π, combined_energy (P : ℕ) sc.n (st (e.up π)) (st (e.lo π)) +
      ∑ i, cross_sum_p_adic (P : ℕ) sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = sum_st_diagonal sc.n st := by
    unfold sum_st_diagonal combined_energy
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, root_continuity_and_factorization.up, root_continuity_and_factorization.lo]
  have top_val_eq : ∑ π, additive_combinatorics_sieve.Cone.top_val (P : ℕ) sc.n (st (e.lo π)) +
      ∑ i, additive_combinatorics_sieve.Cone.top_val (P : ℕ) sc.n (st (e (Sum.inr i))) = sum_lo_plus_inr e sc.n st := by
    unfold sum_lo_plus_inr
    simp only [hm]
  beta_reduce at key
  rw [gram_det_result, top_val_eq, coe_to_nnreal_eq] at key
  exact key

end spectral_character_approximation.global_zeta_properties.cone_operator_inequality

