module
public import Proofs.cone_sum_bounds
public import Proofs.cone_relation_decomposition
public import Proofs.cone_measure_decomposition
public import Proofs.cone_measure_decomposition_2
public import Proofs.measurable_cone_partition
public import Proofs.cone_entropy_interpolation
public import Proofs.cone_variance_bound
public import Proofs.cone_evaluation_bounds_2
public import Proofs.cone_set_integrability
public import Proofs.p_adic_grid_measure
public import Proofs.modular_pair_constructions_2
public import Proofs.kernel_equivariance_local

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.approximation_error_and_energy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : product_finite_type → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : product_finite_type → ZMod (p ^ n)}


theorem bounded_measurable_implies_integrable_approximation_error_and_energy_bounds {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ, |f μ| ≤ C) :
    Integrable f (inverse_measure_on_Ico p) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using hC μ)

theorem nonneg_bounded_implies_integrable {f : ℝ → ℝ≥0} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ open_interval_one_to_p p, (f μ : ℝ) ≤ C) :
    Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ)) (inverse_measure_on_Ico p) := by
  refine bounded_measurable_implies_integrable_approximation_error_and_energy_bounds (p := p) (measurable_coe_nnreal_real.comp (hf.indicator cone_set_is_measurable)) (max C 0)
    fun μ => ?_
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, NNReal.abs_eq]
    exact (hC μ hμ).trans (le_max_left _ _)
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]

theorem indicator_of_measurable_set_is_measurable {U : Set ℝ} (hU : MeasurableSet U) : Measurable (combined_subspace U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem cone_measure_le_p (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) (μ : ℝ) : (combined_subspace U μ : ℝ) ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [combined_subspace, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (by linarith [h.1] : (0 : ℝ) ≤ μ)]
    exact h.2.le
  · simp [combined_subspace, Set.indicator_of_notMem hμ]

theorem integrable_indicator_on_support (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) :
    Integrable (fun μ => (combined_subspace U μ : ℝ)) (inverse_measure_on_Ico p) :=
  bounded_measurable_implies_integrable_approximation_error_and_energy_bounds (p := p) (measurable_coe_nnreal_real.comp (indicator_of_measurable_set_is_measurable hU)) p fun μ => by
    rw [NNReal.abs_eq]; exact cone_measure_le_p hW hUI μ

omit [Fact p.Prime] in
theorem indicator_vanishes_outside_cone_integral_properties {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) {μ : ℝ} (hμ : μ ∉ open_interval_one_to_p p) : combined_subspace U μ = 0 := by
  have : μ ∉ U := fun h => hμ (hUI h)
  simp [combined_subspace, Set.indicator_of_notMem this]

theorem nnreal_subtraction_lipschitz_approximation_error_and_energy_bounds (x y x' y' : ℝ≥0) :
    |((x - y : ℝ≥0) : ℝ) - ((x' - y' : ℝ≥0) : ℝ)| ≤ |(x : ℝ) - x'| + |(y : ℝ) - y'| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  rcases le_total ((x : ℝ) - y) 0 with h1 | h1 <;> rcases le_total ((x' : ℝ) - y') 0 with h2 | h2 <;>
    simp only [max_eq_right h1, max_eq_left h1, max_eq_right h2, max_eq_left h2] <;>
    cases abs_cases ((x : ℝ) - x') <;> cases abs_cases ((y : ℝ) - y') <;> cases abs_cases (((x : ℝ) - y) - (x' - y')) <;>
    first | (rw [abs_of_nonneg (by linarith)]; linarith) | (rw [abs_of_nonpos (by linarith)]; linarith) | linarith



theorem pair_preserves_property {L₁ L₂ : product_finite_type → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L₁ L₂) (hE : uniform_random_variable (shifted_pair E₁ E₂)) :
    uniform_random_variable (shifted_pair L₁ L₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact modular_pair_constructions.unit_matrix_preserves_relation hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

omit [W.IsDense] in
theorem cone_ball {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : decreasing_truncated_sequence_prop n (truncate_at_j j γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold truncate_at_j; split_ifs
    · exact hm
    · exact measurable_const
  · unfold truncate_at_j; split_ifs
    · exact hB μ
    · simp
  · unfold truncate_at_j; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · simp
    · exact le_rfl
  · unfold truncate_at_j; funext μ; simp [show ¬ m < j by omega]

theorem scalar_mult_labeling_count {L₁ : product_finite_type → ZMod (p ^ n)} (hW : prime_interval_and_condition_prop) (hL : uniform_random_variable L₁) (t : ℝ≥0) :
    t • kernel_quotient_path_construction W L₁ = mollifier_function_construction S n (truncate_at_j n fun _ => t) L₁ := by
  have h1 := cone_constant_one_identity S hW (le_refl n) hL
  have h_main_bound_3 : residual_map p n ∘ L₁ = L₁ := by funext ω; simp [residual_map]
  rw [h_main_bound_3] at h1
  have hs := cone_construction_smul S (cone_ball (n := n) (γ := fun _ => (1 : ℝ≥0)) measurable_const
    ⟨1, fun _ => le_rfl⟩ le_rfl) t hL
  have he : t • truncate_at_j n (fun _ => (1 : ℝ≥0)) = truncate_at_j n (fun _ => t) := by
    funext i μ
    simp only [truncate_at_j, Pi.smul_apply]
    split_ifs <;> simp
  rw [he] at hs
  rw [hs, ← h1]
  rfl

theorem scaled_weight_upper_bound {φ : ℕ → ℝ → ℝ≥0} (hφ : decreasing_truncated_sequence_prop n φ) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (hF : cone_relation E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : product_finite_type → Δ'} (hZ' : Indep L Z') :
    t * top_val p n φ ≤ inner_product_form (t • kernel_quotient_path_construction W (shifted_pair L Z')) (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := by
  rw [← cone_image_diagonal_constancy S hφ hE v, cone_decomposition_additive S hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF]
  have h_reg_cond := pair_preserves_property hF hE
  have h1 := additive_pairing (t • kernel_quotient_path_construction W (shifted_pair L Z')) (mollifier_function_construction S n φ L) (mollifier_function_construction S n φ L')
  rw [inner_smul_left_nnreal, inner_smul_left_nnreal, cone_inner_product_with_W_indep S hφ h_reg_cond.fst_2 hZ'] at h1
  have hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (kernel_quotient_path_construction W (shifted_pair L Z')) := (W_Z_satisfies_predicate (Loc.shifted_pair hZ'.1 hZ'.2.1)).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (Loc.shifted_pair hZ'.1 hZ'.2.1)
  have h2 := S_P_pos S hφ h_reg_cond.snd hu
  rw [inner_symm_normed_cone_structure] at h2
  have ht : (0 : ℝ) ≤ t := t.2
  nlinarith

theorem constant_weight_scaling {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) (t : ℝ≥0) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun _ => t) (combined_subspace U) = t * integral_single p (combined_subspace U) := by
  unfold inner_product_module_map_teichmuller integral_single
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, combined_subspace, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [combined_subspace, Set.indicator_of_notMem hμ]

theorem weighted_sum_nonneg_approximation_error_and_energy_bounds {Δ' : Type} {Z' : product_finite_type → Δ'} (hZ' : Loc Z') (t : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e) (hE : uniform_random_variable (shifted_pair E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ inner_product_form (t • kernel_quotient_path_construction W Z') (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ w) := by
  have hl := (single_update_comb_eq (p := p) hE w).1
  have hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (kernel_quotient_path_construction W Z') := (W_Z_satisfies_predicate hZ').coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hZ'
  have h1 := additive_pairing (t • kernel_quotient_path_construction W Z') (mollifier_function_construction S n b (one_point_linear_combo E₁ E₂ w)) (mollifier_function_construction S n e (one_point_swap_combo E₁ E₂ w))
  have h2 := S_P_pos S hb hl.fst_2 hu
  have h3 := S_P_pos S he hl.snd hu
  rw [inner_symm_normed_cone_structure] at h2 h3
  rw [inner_smul_left_nnreal, inner_smul_left_nnreal] at h1
  have ht : (0 : ℝ) ≤ t := t.2
  have : 0 ≤ (t : ℝ) * inner_product_form (kernel_quotient_path_construction W Z') (mollifier_function_construction S n b (one_point_linear_combo E₁ E₂ w)) +
      t * inner_product_form (kernel_quotient_path_construction W Z') (mollifier_function_construction S n e (one_point_swap_combo E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem main_lower_bound_approximation_error_and_energy_bounds (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (h_ideal_factor : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card)
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) (boolean_component_weight : v ∉ N) (hF : cone_relation E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : product_finite_type → Δ'}
    (hZ' : Indep L Z') :
    m * (t * integral_single p (combined_subspace U)) + ((min t hi.toNNReal : ℝ≥0) : ℝ) * integral_single p (combined_subspace U) *
        (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (t • kernel_quotient_path_construction W (shifted_pair L Z')) (cone_normalized_average S n N U m E₁ E₂) := by
  have h_reg_cond := pair_preserves_property hF hE
  rw [(indep_pair_map_add_and_orthogonal hZ').1, smul_dist_add, scalar_mult_labeling_count S hW h_reg_cond.fst_2 t]
  have hb := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (cone_normalized_average S n N U m E₁ E₂) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v)
    (mollifier_function_construction S n (truncate_at_j n fun _ => t) L) (t • kernel_quotient_path_construction W Z')
  have hgb : ∃ B : ℝ≥0, ∀ μ, combined_subspace U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [combined_subspace, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_ideal_factor hμ).2
    · simp [combined_subspace, Set.indicator_of_notMem hμ]⟩
  have hg := cone_sum_bound_by_norm S hW hU hUI hm hk hE (t • kernel_quotient_path_construction W Z')
  have hpos : 0 ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, inner_product_form (t • kernel_quotient_path_construction W Z')
      (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ w) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
    exact weighted_sum_nonneg_approximation_error_and_energy_bounds S hZ'.2.1 t (cone_ball (indicator_of_measurable_set_is_measurable hU) hgb (by omega))
      (cone_ball (indicator_of_measurable_set_is_measurable hU) hgb (by omega)) hE w
  have hpb := cone_main_lower_bound S hW hU hUI hlo h_ideal_factor hm hk hE boolean_component_weight hF (r := fun _ => t) measurable_const
    ⟨t, fun _ => le_rfl⟩ (t := min t hi.toNNReal)
    (by rw [NNReal.coe_min, Real.coe_toNNReal _ hhi]; exact min_le_right _ _) (fun _ _ => min_le_left _ _)
  rw [constant_weight_scaling hUI] at hpb
  linarith


theorem measurable_aggregated_function {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (m : ℕ) (hd : ∀ w, Measurable (d w m)) :
    Measurable (cone_defect_term N d m) := by
  unfold cone_defect_term
  refine Measurable.real_toNNReal ((Finset.measurable_sum _ fun w _ => ?_).sub (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((measurable_coe_nnreal_real.comp (hd w)).min measurable_id)).sub
    (measurable_coe_nnreal_real.comp (hd w))

omit [Fact p.Prime] in
theorem aggregated_function_bounded (hW : prime_interval_and_condition_prop) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ}
    (hμ : μ ∈ open_interval_one_to_p p) : (cone_defect_term N d m μ : ℝ) ≤ N.card * p := by
  rw [hW.1 p] at hμ
  have hμ0 : 0 < μ := by linarith [hμ.1]
  have hμp : μ ≤ p := hμ.2.le
  unfold cone_defect_term
  rw [Real.coe_toNNReal']
  refine max_le ?_ (by positivity)
  have hs : ∑ w ∈ N, (2 * min (d w m μ : ℝ) μ - d w m μ) ≤ ∑ w ∈ N, (p : ℝ) :=
    Finset.sum_le_sum fun w _ => by
      have h1 := min_le_left (d w m μ : ℝ) μ
      have h2 := min_le_right (d w m μ : ℝ) μ
      linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  linarith

theorem aggregated_difference_bounded {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(cone_defect_term N (a₁ - c₁) m μ : ℝ) - cone_defect_term N (a₂ - c₂) m μ| ≤ N.card * (2 * δ) := by
  refine (cone_diff_lipschitz (N := N) (a₁ - c₁) (a₂ - c₂) m μ).trans ?_
  have : ∑ v ∈ N, |((a₁ - c₁) v m μ : ℝ) - (a₂ - c₂) v m μ| ≤ ∑ v ∈ N, 2 * δ :=
    Finset.sum_le_sum fun v _ => by
      simp only [Pi.sub_apply]
      have := nnreal_subtraction_lipschitz_approximation_error_and_energy_bounds (a₁ v m μ) (c₁ v m μ) (a₂ v m μ) (c₂ v m μ)
      linarith [(nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat v).1, (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat v).2]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this

theorem combined_aggregated_difference_bounded {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(cone_lower_bound_cone_evaluation_decomposition_2 N a₁ c₁ m μ : ℝ) - cone_lower_bound_cone_evaluation_decomposition_2 N a₂ c₂ m μ| ≤ N.card * (2 * δ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat OnePoint.infty).1
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have hg := aggregated_difference_bounded (N := N) m μ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    have hS : |((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) - ((∑ v ∈ N, (a₂ v m μ + c₂ v m μ) : ℝ≥0) : ℝ)| ≤
        N.card * (2 * δ) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ v ∈ N, |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)| ≤ ∑ v ∈ N, 2 * δ :=
        Finset.sum_le_sum fun v _ => by
          have h1 := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat v).1
          have h2 := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat v).2
          calc |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)|
              = |((a₁ v m μ : ℝ) - a₂ v m μ) + (c₁ v m μ - c₂ v m μ)| := by ring_nf
            _ ≤ |(a₁ v m μ : ℝ) - a₂ v m μ| + |(c₁ v m μ : ℝ) - c₂ v m μ| := abs_add_le _ _
            _ ≤ 2 * δ := by linarith
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have ht := nnreal_subtraction_lipschitz_approximation_error_and_energy_bounds (∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) (cone_defect_term N (a₁ - c₁) m μ)
      (∑ v ∈ N, (a₂ v m μ + c₂ v m μ)) (cone_defect_term N (a₂ - c₂) m μ)
    rw [← sub_div, abs_div, abs_two]
    linarith
  · simp only [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, abs_zero]
    positivity

theorem sum_bound_by_log {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {galois_orbit_finiteness_2 analytic_group_data D : ℝ}
    (hCf : ∀ μ ∈ open_interval_one_to_p p, (f μ : ℝ) ≤ galois_orbit_finiteness_2) (strong_kernel_prop : ∀ μ ∈ open_interval_one_to_p p, (g μ : ℝ) ≤ analytic_group_data) (hD : 0 ≤ D)
    (h : ∀ μ ∈ open_interval_one_to_p p, (f μ : ℝ) ≤ g μ + D) :
    integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) ≤ integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) + D * (inverse_measure_on_Ico p).real Set.univ := by
  unfold integral_single
  have hi := (nonneg_bounded_implies_integrable hg strong_kernel_prop).add (integrable_const D)
  calc ∫ μ, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) ∂inverse_measure_on_Ico p ≤ ∫ μ, ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) + D) ∂inverse_measure_on_Ico p := by
        refine integral_mono (nonneg_bounded_implies_integrable hf hCf) hi fun μ => ?_
        by_cases hμ : μ ∈ open_interval_one_to_p p
        · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]; exact h μ hμ
        · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, hD]
    _ = ∫ μ, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) ∂inverse_measure_on_Ico p + D * (inverse_measure_on_Ico p).real Set.univ := by
        rw [integral_add (nonneg_bounded_implies_integrable hg strong_kernel_prop) (integrable_const D), integral_const, smul_eq_mul, mul_comm]

theorem entropy_bound_by_log {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {galois_orbit_finiteness_2 analytic_group_data D : ℝ}
    (hCf : ∀ μ ∈ open_interval_one_to_p p, (f μ : ℝ) ≤ galois_orbit_finiteness_2) (strong_kernel_prop : ∀ μ ∈ open_interval_one_to_p p, (g μ : ℝ) ≤ analytic_group_data) (hD : 0 ≤ D)
    (h : ∀ μ ∈ open_interval_one_to_p p, (f μ : ℝ) ≤ g μ + D) (t : ℝ≥0) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min t μ.toNNReal) ≤
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min t μ.toNNReal) + D * t * (inverse_measure_on_Ico p).real Set.univ := by
  unfold inner_product_module_map_teichmuller
  have hw : Measurable fun μ : ℝ => min t μ.toNNReal := measurable_const.min measurable_real_toNNReal
  have hwb : ∀ μ, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) ≤ t := fun μ => by
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
  have h_wm_formula : Measurable fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) :=
    measurable_coe_nnreal_real.comp (hw.indicator cone_set_is_measurable)
  have H_product_rule : ∀ {F : ℝ → ℝ≥0} (hF : Measurable F) {C : ℝ} (hC : ∀ μ ∈ open_interval_one_to_p p, (F μ : ℝ) ≤ C),
      Integrable (fun μ => ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p F μ * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ)) (inverse_measure_on_Ico p) := by
    intro F hF C hC
    refine bounded_measurable_implies_integrable_approximation_error_and_energy_bounds (p := p) ?_ (max C 0 * t) fun μ => ?_
    · simp only [NNReal.coe_mul]
      exact (measurable_coe_nnreal_real.comp (hF.indicator cone_set_is_measurable)).mul h_wm_formula
    · simp only [NNReal.coe_mul, abs_mul, NNReal.abs_eq]
      refine mul_le_mul ?_ (hwb μ) (by positivity) (by positivity)
      by_cases hμ : μ ∈ open_interval_one_to_p p
      · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]; exact (hC μ hμ).trans (le_max_left _ _)
      · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
  have hi := (H_product_rule hg strong_kernel_prop).add (integrable_const (D * t))
  calc ∫ μ, ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) ∂inverse_measure_on_Ico p
        ≤ ∫ μ, (((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) + D * t) ∂inverse_measure_on_Ico p := by
        refine integral_mono (H_product_rule hf hCf) hi fun μ => ?_
        simp only [NNReal.coe_mul]
        have hw0 : (0 : ℝ) ≤ additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => min t μ.toNNReal) μ := NNReal.coe_nonneg _
        by_cases hμ : μ ∈ open_interval_one_to_p p
        · have e1 : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) = f μ := by simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
          have e2 : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) = g μ := by simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
          rw [e1, e2]
          have := h μ hμ
          have := hwb μ
          nlinarith
        · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
          positivity
    _ = _ := by
        rw [integral_add (H_product_rule hg strong_kernel_prop) (integrable_const _), integral_const, smul_eq_mul]
        simp only [NNReal.coe_mul]
        ring



theorem measurable_and_uniformly_bounded_integral {a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, decreasing_truncated_sequence_prop n (a₁ w))
    (hc : ∀ w, decreasing_truncated_sequence_prop n (c₁ w)) (m : ℕ) :
    Measurable (cone_lower_bound_cone_evaluation_decomposition_2 N a₁ c₁ m) ∧ ∃ C : ℝ, ∀ μ ∈ open_interval_one_to_p p, (cone_lower_bound_cone_evaluation_decomposition_2 N a₁ c₁ m μ : ℝ) ≤ C := by
  choose galois_orbit_integer_forms h_sq_eq using fun w => (ha w).2.1
  choose centralizer_extension hBc using fun w => (hc w).2.1
  have hg := measurable_aggregated_function (N := N) (d := a₁ - c₁) m fun w => ((ha w).1 m).sub ((hc w).1 m)
  refine ⟨?_, ⟨∑ w ∈ N, ((galois_orbit_integer_forms w : ℝ) + centralizer_extension w), fun μ hμ => ?_⟩⟩
  · unfold cone_lower_bound_cone_evaluation_decomposition_2
    refine Measurable.indicator ?_ cone_set_is_measurable
    have hs : Measurable fun μ => ∑ v ∈ N, (a₁ v m μ + c₁ v m μ) :=
      Finset.measurable_sum N fun w _ => ((ha w).1 m).add ((hc w).1 m)
    exact (hs.sub hg).div_const 2
  · simp only [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have h1 : ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - cone_defect_term N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) ≤
        ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 tsub_le_self
    have h2 : ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) ≤ ∑ w ∈ N, ((galois_orbit_integer_forms w : ℝ) + centralizer_extension w) := by
      push_cast
      exact Finset.sum_le_sum fun w _ => add_le_add (NNReal.coe_le_coe.2 (h_sq_eq w m μ))
        (NNReal.coe_le_coe.2 (hBc w m μ))
    have h3 : (0 : ℝ) ≤ ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - cone_defect_term N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) :=
      NNReal.coe_nonneg _
    linarith


end additive_combinatorics_sieve.approximation_error_and_energy_bounds
